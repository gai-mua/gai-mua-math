module

public import GaiMua.Core.Bytes.Ncb1
public import GaiMua.Core.Bytes.Sha256
public import GaiMua.Core.Bytes.Json

/-!
# Digest frames and digest domains (§19.2, `[GM-ART-012]`, `[GM-ART-014]`, `[GM-ART-016]`; §21.4, `[GM-ART-033]`)

A digest is SHA-256 over the frame `NCB1(domain_tag, schema_id, schema_digest, canonical_profile_id,
canonical_value_bytes)`, each element prefixed by its minimal LEB128 length [S01, Vol. III, §87.6, p. 9680]. Each
registered domain admits exactly one profile; the two binding domains are the literals of the sources
([S01, Vol. V, Ch. 8, p. 11958]; [S01, Vol. VI, §3.2, p. 13097]) and the legacy root-set form is refused. The
registry is mirrored by `gaimua.canon.frame` in Python and compared by the shared vectors.
-/

@[expose] public section

namespace GaiMua.Frame

def ncb1 : String := "NCB-1"
def jcs : String := "RFC8785-JCS"
def algorithm : String := "sha-256"
def envelopeDomain : String := "GAI-MUA/V5/ARTIFACT-ENVELOPE-CONSTITUTIONAL-BINDING/v1"
def evolutionDomain : String := "GAI-MUA/V6/CONSTITUTIONAL-BINDING/v1"
def legacyDomains : List String := ["GAI-MUA/V5/ROOT-SET/v1"]

/-- The registered domains and the one profile each admits. -/
def domains : List (String × String) := [
  (envelopeDomain, ncb1),
  (evolutionDomain, ncb1),
  ("GAI-MUA/ENGINE-VALUE/v1", ncb1),
  ("GAI-MUA/JCS/EVIDENCE-PACKAGE/v1", jcs),
  ("GAI-MUA/JCS/EDGE-RECORD/v1", jcs),
  ("GAI-MUA/JCS/MANIFEST/v1", jcs),
  ("GAI-MUA/JCS/KERNEL-RPC/v1", jcs),
  ("GAI-MUA/JCS/KERNEL-ENVIRONMENT/v1", jcs),
  ("GAI-MUA/JCS/ARTIFACT-PAYLOAD/v1", jcs),
  ("GAI-MUA/JCS/ARTIFACT-RECORD/v1", jcs)]

structure Digest where
  algorithm : String
  domain : String
  profile : String
  hex : String

def Digest.toJson (d : Digest) : Json :=
  .obj [("algorithm", .str d.algorithm), ("digest", .str d.hex), ("domain", .str d.domain),
    ("profile", .str d.profile)]

def checkDomain (domain profile : String) : Ncb1.R Unit :=
  if legacyDomains.contains domain then Ncb1.fail "F-BIND-LEGACY-FORM" s!"the legacy form {domain} is refused"
  else match domains.lookup domain with
    | none => Ncb1.fail "F-BYT-DOMAIN-UNREGISTERED" s!"{domain} is not a registered digest domain"
    | some p => if p == profile then .ok ()
      else Ncb1.fail "F-BYT-PROFILE-SUBSTITUTED" s!"{domain} requires {p}, not {profile}"

def lp (b : ByteArray) : ByteArray := Ncb1.leb128 b.size ++ b

/-- The frame over which a digest is computed. -/
@[gaimua_req "GM-ART-012" "GM-ART-014"]
def frame (domain schemaId : String) (schemaDigest : ByteArray) (profile : String) (payload : ByteArray) :
    Ncb1.R ByteArray := do
  checkDomain domain profile
  .ok (lp domain.toUTF8 ++ lp schemaId.toUTF8 ++ lp schemaDigest ++ lp profile.toUTF8 ++ lp payload)

/-- SHA-256 over the frame, with algorithm, domain and profile recorded. -/
@[gaimua_req "GM-ART-014" "GM-ART-016"]
def digest (domain schemaId : String) (schemaDigest : ByteArray) (profile : String) (payload : ByteArray) :
    Ncb1.R Digest := do
  let f ← frame domain schemaId schemaDigest profile payload
  .ok ⟨algorithm, domain, profile, Hex.encode (Sha256.hash f)⟩

/-- Accept a digest for use under `domain`; a digest of another domain is refused. -/
@[gaimua_req "GM-ART-014"]
def accept (d : Digest) (domain : String) : Ncb1.R Digest :=
  if d.algorithm != algorithm then Ncb1.fail "F-BYT-ALGORITHM-UNRECORDED" s!"unknown digest algorithm '{d.algorithm}'"
  else if d.domain != domain then Ncb1.fail "F-BYT-DOMAIN-REUSED" s!"a digest under {d.domain} is offered under {domain}"
  else .ok d

/-- The digest of a JSON document under a JCS domain. -/
def jcsDigest (domain schemaId : String) (j : Json) : Ncb1.R Digest :=
  digest domain schemaId ByteArray.empty jcs (Json.canonicalBytes j)

end GaiMua.Frame

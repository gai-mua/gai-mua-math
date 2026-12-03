module

public import GaiMua.Core.Artifact.Check

/-!
# The record shapes of Parts I and III

One `Shape` per record of the chapters, with the fields the chapter's record table marks `required`, the rule each
value must satisfy, and the chapter's failure identifiers for an absent field and for a malformed one. A field the
table marks optional or derived is not in the shape (a derived field is computed, never supplied). The semantic
checks that go beyond the presence and form of fields are in the neighbouring modules; each starts with the shape.
-/

@[expose] public section

namespace GaiMua.Shapes

open Check Rule

def statusCodes : List String := ["E", "S", "D", "R", "C", "O", "Q"]

/-! ## Part I -/

/-- `CompiledTask` (§1.9): the six bindings of `[GM-KER-001]` and the epoch binding. -/
def compiledTask : Shape := ⟨"CompiledTask", [
  ("task_id", str), ("world_ref", str), ("target", nonnull), ("assumption_closure", arr),
  ("supported_fragment", str), ("resource_envelope", obj), ("permitted_operations", arr),
  ("constitutional_binding_ref", str)], "F-KER-TASK-UNBOUND", "F-KER-TASK-UNBOUND"⟩

/-- `ObstructionArtifact` (§1.9). -/
def obstructionArtifact : Shape := ⟨"ObstructionArtifact", [
  ("obstruction_id", str), ("task_ref", str), ("kind", oneOf ["MissingConstruction", "ExpressivityPressure"]),
  ("missing", nonnull), ("locus", nonnull), ("world_ref", str), ("does_not_establish", str)],
  "F-ENV-FIELD-ABSENT", "F-ENV-FIELD-ABSENT"⟩

/-- `PlaneAssignment` (§3.14). -/
def planeAssignment : Shape := ⟨"PlaneAssignment", [
  ("capability_id", str), ("plane", oneOf ["A", "B", "C", "D", "E"]), ("component_refs", nonemptyArr),
  ("enforcement", oneOf ["UnforgeableCapability"]), ("epoch_id", str)], "F-PLN-CAP-UNASSIGNED", "F-PLN-ENFORCEMENT-WEAK"⟩

/-- `PlaneCrossingRefusal` (§3.14). -/
def planeCrossingRefusal : Shape := ⟨"PlaneCrossingRefusal", [
  ("refusal_id", str), ("attempted_crossing", oneOf ["B_to_D", "C_to_D_without_A", "E_broadening"]),
  ("requester", str), ("artifact_ref", str), ("does_not_establish", str)], "F-PLN-B-TO-D", "F-PLN-B-TO-D"⟩

/-- `AuthorityIdentity` (§3.11, `[GM-PRM-019]`): six fields. -/
def authorityIdentity : Shape := ⟨"AuthorityIdentity", [
  ("principal", str), ("principal_kind", str), ("authority_roles", nonemptyArr), ("authority_epoch", str),
  ("allowed_inputs", arr), ("allowed_dispositions", arr)], "F-PLN-CAP-UNASSIGNED", "F-PLN-CAP-UNASSIGNED"⟩

/-- `TheoremCard` (§3.12, `[GM-KER-042]`). -/
def theoremCard : Shape := ⟨"TheoremCard", [
  ("normalised_statement", str), ("hypotheses", arr), ("ambient_world", str), ("binders", arr),
  ("quantifiers", arr), ("conclusion", str), ("source_locator", str)], "F-STS-E-WITHOUT-SOURCE", "F-STS-E-WITHOUT-SOURCE"⟩

/-- `FormalTask` (§3.12, `[GM-KER-042]`). -/
def formalTask : Shape := ⟨"FormalTask", [
  ("binders", arr), ("hypotheses", arr), ("quantifiers", arr), ("source_claim_ref", str)],
  "F-STS-E-WITHOUT-SOURCE", "F-STS-E-WITHOUT-SOURCE"⟩

/-- `TranslationWitness` (§3.12, `[GM-KER-041]`): the direction is required. -/
def translationWitness : Shape := ⟨"TranslationWitness", [
  ("source_ref", str), ("target_ref", str), ("direction", oneOf ["source_to_target", "target_to_source"])],
  "F-STS-E-WITHOUT-SOURCE", "F-STS-E-WITHOUT-SOURCE"⟩

/-- `EventEnvelope` (§3.13, `[GM-RUN-002]`): idempotency scope and key. -/
def eventEnvelope : Shape := ⟨"EventEnvelope", [
  ("event_id", str), ("idempotency_scope", str), ("idempotency_key", str), ("payload", nonnull)],
  "F-KER-OP-NOT-PERMITTED", "F-KER-OP-NOT-PERMITTED"⟩

/-- `StatusAssertion` (§4.11): the claim key of `[GM-STS-004]`. -/
def statusAssertion : Shape := ⟨"StatusAssertion", [
  ("assertion_id", str), ("subject_ref", str), ("aspect", str), ("world_ref", str), ("scope", nonnull),
  ("version", str), ("authority", str), ("status", oneOf statusCodes), ("evidence_refs", arr)],
  "F-STS-TEXT-IDENTITY", "F-STS-COMPOSITE"⟩

/-- `DependencyAdmission` (§4.11, `[GM-STS-008]`): the seven admission fields. -/
def dependencyAdmission : Shape := ⟨"DependencyAdmission", [
  ("dependent_ref", str), ("dependency_ref", str), ("world_map", nonnull), ("scope_embedding", nonnull),
  ("relation_profile", str), ("hypotheses", arr), ("freshness", str)],
  "F-STS-ADMISSION-INCOMPLETE", "F-STS-ADMISSION-INCOMPLETE"⟩

/-- The typed architecture failure of §4.10 (`[GM-ART-058]`). -/
def architectureFailure : Shape := ⟨"ArchitectureFailure", [
  ("error_code", str), ("error_family", str), ("stage", str), ("offending_ref_or_field", str),
  ("retryability", oneOf ["Retryable", "NotRetryable", "RetryableWithDelta"]), ("causal_refs", arr),
  ("diagnostic", str)], "F-STS-COLLAPSED-REPORT", "F-STS-COLLAPSED-REPORT"⟩

/-- `PromotionDossier` (§5.9). -/
def promotionDossier : Shape := ⟨"PromotionDossier", [
  ("dossier_id", str), ("subject_ref", str), ("from_status", oneOf statusCodes), ("to_status", oneOf statusCodes),
  ("dependency_closure_ref", str), ("independence_evidence", obj), ("covered_scope", nonnull)],
  "F-PRM-INPUT-ABSENT", "F-PRM-INPUT-ABSENT"⟩

/-- `RetractionRecord` (§5.4, §25.6; `[GM-PRM-029]`, `[GM-ART-056]`). -/
def retractionRecord : Shape := ⟨"RetractionRecord", [
  ("subject_ref", str), ("affected_roles", nonemptyArr), ("affected_scope", nonnull), ("reason_code", str),
  ("dependency_snapshot", str)], "F-PRM-INPUT-ABSENT", "F-PRM-INPUT-ABSENT"⟩

/-- `RollbackBundle` (§5.5, `[GM-PRM-030]`). -/
def rollbackBundle : Shape := ⟨"RollbackBundle", [
  ("bundle_id", str), ("predecessor_bundle_ref", str), ("dependency_lock_ref", str), ("store_snapshot_ref", str)],
  "F-PRM-INPUT-ABSENT", "F-PRM-INPUT-ABSENT"⟩

/-- `EpochResolvedRootValueRef` (§21.6). -/
def rootValueRef : Shape := ⟨"EpochResolvedRootValueRef", [
  ("artifact_ref", str), ("canonical_hash", digest), ("schema_ref", str), ("executable_or_service_identity_ref", str),
  ("semantic_closure_ref", str), ("dependency_lock_ref", str), ("root_epoch_id", str)], "F-BIND-OMITTED", "F-BIND-OMITTED"⟩

/-- `ConstitutionalBinding` (§21.6). -/
def constitutionalBinding : Shape := ⟨"ConstitutionalBinding", [
  ("contract_epoch", str), ("ordered_stable_root_role_value_refs", arr), ("digest_domain", str),
  ("constitutional_binding_digest", digest)], "F-BIND-OMITTED", "F-BIND-OMITTED"⟩

/-- `SuccessorRoot` (§6.5, `[GM-KER-015]`, `[GM-PRM-009]`): the five things a succession needs. -/
def successorRoot : Shape := ⟨"SuccessorRoot", [
  ("review_ref", str), ("human_authorisation_ref", str), ("migration_evidence_ref", str), ("replay_ref", str),
  ("predecessor_image_ref", str)], "F-ROT-SUCCESSION-INCOMPLETE", "F-ROT-SUCCESSION-INCOMPLETE"⟩

/-- `IndependenceRecord` (§7.12). -/
def independenceRecord : Shape := ⟨"IndependenceRecord", [
  ("producer", str), ("checker", str), ("executable_version", oneOf ["Separated", "Shared"]),
  ("mutable_state", oneOf ["Separated", "Shared"]), ("evaluation_data", oneOf ["Separated", "Shared", "NotApplicable"]),
  ("credentials", oneOf ["Separated", "Shared"]), ("execution_domain", oneOf ["Separated", "Shared"]),
  ("institutional_responsibility", oneOf ["Separated", "Shared"]), ("attested_by", str)],
  "F-SLF-INDEPENDENCE-BY-PROCESS", "F-SLF-INDEPENDENCE-BY-PROCESS"⟩

/-- `EvaluationReport` (§7.9, `[GM-KER-046]`). -/
def evaluationReport : Shape := ⟨"EvaluationReport", [
  ("evaluator", str), ("evaluator_version", str), ("evaluator_binding_ref", str), ("subject_ref", str)],
  "F-SLF-INDEPENDENCE-BY-PROCESS", "F-SLF-INDEPENDENCE-BY-PROCESS"⟩

/-- `IndependenceFailure` (§7.10, `[GM-KER-047]`). -/
def independenceFailure : Shape := ⟨"IndependenceFailure", [
  ("subject_ref", str), ("judgment_requested", str), ("dimension", str)],
  "F-SLF-INDEPENDENCE-BY-PROCESS", "F-SLF-INDEPENDENCE-BY-PROCESS"⟩

/-- `StateRecord` and `Observation` (§7.7, `[GM-KER-044]`). -/
def stateRecord : Shape := ⟨"StateRecord", [("state_id", str), ("module_version", str), ("parent_states", arr)],
  "F-SLF-FLOW-SHORTCUT", "F-SLF-FLOW-SHORTCUT"⟩
def observation : Shape := ⟨"Observation", [("observed_state", str), ("observer", str)],
  "F-SLF-FLOW-SHORTCUT", "F-SLF-FLOW-SHORTCUT"⟩

/-- `AbstentionRecord` (§8.11 with §8.4, `[GM-ART-006]`, `[GM-ART-060]`, `[GM-ART-061]`). -/
def abstentionRecord : Shape := ⟨"AbstentionRecord", [
  ("abstention_id", str), ("decision", nonnull), ("attempted_action", str), ("reason_code", str),
  ("required_evidence", arr), ("unavailable", nonemptyArr), ("scope", nonnull), ("known_scope", nonnull),
  ("unsupported_scope", nonnull), ("partial_evidence", arr), ("resources_consumed", nonnull),
  ("retry_conditions", arr), ("authorisation_effect", oneOf ["None"])],
  "F-ABS-ABSTENTION-INCOMPLETE", "F-ABS-ABSTENTION-INCOMPLETE"⟩

/-- `UncertaintyRecord` (§8.11 with §8.6, `[GM-ART-009]`, `[GM-ART-063]`). -/
def uncertaintyRecord : Shape := ⟨"UncertaintyRecord", [
  ("claim_ref", str), ("uncertainty_kind", str), ("method", str), ("population", nonnull),
  ("monitoring_coverage", nonnull), ("support_region", nonnull), ("interval_basis", str)],
  "F-ABS-UNCERTAINTY-AS-CONFIDENCE", "F-ABS-UNCERTAINTY-AS-CONFIDENCE"⟩

/-- A typed failure (§8.7, `[GM-ART-064]`). -/
def typedFailure : Shape := ⟨"TypedFailure", [
  ("failure_family", str), ("detected_by", str), ("subject_producer", str)],
  "F-ABS-SILENT-TERMINAL", "F-ABS-SILENT-TERMINAL"⟩

/-- `FailureEvidenceBundle` (§8.8, `[GM-ART-065]`): the six parts. -/
def failureBundle : Shape := ⟨"FailureEvidenceBundle", [
  ("state", nonnull), ("request", nonnull), ("result", nonnull), ("failure", nonnull), ("checker_receipt", nonnull),
  ("evaluator_report", nonnull)], "F-ABS-SILENT-TERMINAL", "F-ABS-SILENT-TERMINAL"⟩

/-- A selective evaluation (§8.10, `[GM-ART-066]`). -/
def selectiveEvaluation : Shape := ⟨"SelectiveEvaluation", [
  ("covered_population", nonnull), ("coverage_characterisation", str)], "F-ABS-ZERO-OMITTED", "F-ABS-ZERO-OMITTED"⟩

/-! ## Part III -/

/-- `ArtifactEnvelope` (§20.1): the eight fields of `[GM-ART-019]`. -/
def envelope : Shape := ⟨"ArtifactEnvelope", [
  ("record_id", digest), ("payload_id", digest), ("artifact_type", str), ("schema_version", str), ("payload", nonnull),
  ("trace_header", obj), ("lifecycle_state", oneOf ["DRAFTED", "VALIDATED", "SEALED", "SUPERSEDED", "RETRACTED"]),
  ("provenance_edges", arr)], "F-ENV-FIELD-ABSENT", "F-ENV-FIELD-ABSENT"⟩

/-- `TraceHeader` (§20.2): the nine fields of `[GM-ART-021]`. -/
def traceHeader : Shape := ⟨"TraceHeader", [
  ("architecture_id", str), ("foundation_refs", nonemptyArr), ("transformation_ref_disposition", arrOrNull),
  ("source_lineage", arr), ("formal_meaning", nonnull), ("scope_and_bound", nonnull), ("preservation_profile", nonnull),
  ("epistemic_status", oneOf statusCodes), ("proof_or_failure_refs", arr)], "F-ENV-FIELD-ABSENT", "F-ENV-FIELD-ABSENT"⟩

/-- `ProvenanceEdge` (§20.3, `[GM-ART-023]`): the antecedent by content address, and the edge type. -/
def provenanceEdge : Shape := ⟨"ProvenanceEdge", [("antecedent", digest), ("edge_type", str)],
  "F-ENV-EDGE-UNTYPED", "F-ENV-EDGE-BY-NAME"⟩

/-- `WorldSpecification` (§22.1). -/
def world : Shape := ⟨"WorldSpecification", [
  ("world_id", str), ("world_version", str),
  ("categorical_height", oneOf ["ordinary", "bicategorical", "n-truncated", "infinity-categorical", "experimental"]),
  ("ambient_setting", nonnull), ("locality", nonnull), ("structured_objects", arr), ("admissible_relations", arr),
  ("invariant_families", arr), ("logic_profile", nonnull), ("universe_discipline", nonnull), ("assumptions", arr),
  ("supported_fragment", nonnull), ("trace_header", obj)], "F-WLD-FIELD-ABSENT", "F-WLD-FIELD-ABSENT"⟩

/-- `CandidateWorld` (§22.3). -/
def candidateWorld : Shape := ⟨"CandidateWorld", [
  ("world_contract_ref", str), ("proposal_id", str), ("predecessor_world_refs", arr), ("obstruction_refs", nonemptyArr),
  ("operator_profile_refs", nonemptyArr), ("inherited_structures", arr), ("added_structures", arr),
  ("modified_structures", arr), ("forgotten_structures", arr), ("changed_assumptions", arr),
  ("recovery_map_candidates", arr), ("transport_map_candidates", arr),
  ("identity_policy", oneOf ["preserve", "fresh-copy", "quotient-with-witness", "non-identifying-link"]),
  ("supported_probe_fragment", nonnull), ("excluded_claims", arr), ("consistency_obligations", arr),
  ("coherence_obligations", arr), ("admission_checks", arr), ("epistemic_ceiling", oneOf ["R", "O"]),
  ("trace_header", obj)], "F-WLD-DELTA-INCOMPLETE", "F-WLD-CEILING-EXCEEDED"⟩

/-- `PreservationProfile` (§23.2). -/
def preservationProfile : Shape := ⟨"PreservationProfile", [
  ("preserved", arr), ("lost", arr), ("unknown", arr), ("forbidden", arr), ("witness_refs", obj)],
  "F-MAP-PROFILE-INCOMPLETE", "F-MAP-PROFILE-INCOMPLETE"⟩

/-- `WorldMap` (§23.1, §23.3): directed, named, with its variance and universe shift. -/
def worldMap : Shape := ⟨"WorldMap", [
  ("map_id", str), ("source_world", str), ("target_world", str),
  ("variance", oneOf ["covariant", "contravariant"]), ("universe_shift", obj), ("preservation_profile", obj)],
  "F-MAP-VARIANCE-UNRECORDED", "F-MAP-UNDIRECTED"⟩

/-- `Bridge` (§23.4). -/
def bridge : Shape := ⟨"Bridge", [
  ("forward_map", str), ("return_candidates", arr), ("return_obligations", arr),
  ("recovery_disposition", oneOf ["Preserved", "Surrendered", "Open"]), ("preservation_profile", obj)],
  "F-MAP-RECOVERY-IMPLICIT", "F-MAP-RECOVERY-IMPLICIT"⟩

/-- `TransportReceipt` (§23.5). -/
def transportReceipt : Shape := ⟨"TransportReceipt", [
  ("subject_ref", str), ("map_ref", str), ("profile_ref", str), ("properties_used", arr), ("equality_strength", str),
  ("variance_applied", nonnull), ("status_after", oneOf statusCodes), ("does_not_establish", str)],
  "F-MAP-PROFILE-INCOMPLETE", "F-MAP-STRENGTH-RAISED"⟩

/-- `ScopeAndBound` (§24.2). -/
def scopeAndBound : Shape := ⟨"ScopeAndBound", [
  ("scope_kind", oneOf ["Instance", "Family", "Fragment", "Universal"]), ("domain", nonnull), ("parameters", obj),
  ("resource_envelope", obj), ("termination", oneOf ["Guaranteed", "Bounded", "SemiDecision"]),
  ("non_promotion_ceiling", oneOf statusCodes)], "F-ASM-SCOPE-INCOMPLETE", "F-ASM-SCOPE-INCOMPLETE"⟩

/-- `AssumptionClosure` (§24.5). -/
def assumptionClosure : Shape := ⟨"AssumptionClosure", [
  ("closure_id", str), ("direct_hypotheses", arr), ("inherited_hypotheses", arr), ("closure_complete", bool),
  ("conflicts", arr)], "F-ASM-CLOSURE-SHALLOW", "F-ASM-CLOSURE-SHALLOW"⟩

/-- `SupportJudgment` (§24.5). -/
def supportJudgment : Shape := ⟨"SupportJudgment", [
  ("instance_ref", str), ("fragment_ref", str),
  ("support", oneOf ["supported", "near_boundary", "out_of_distribution", "support_unknown"]),
  ("determination_method", str)], "F-ASM-SUPPORT-BINARY", "F-ASM-SUPPORT-BINARY"⟩

/-- `ProofReceipt` (§25.1): the ten fields; target, proof and axiom closure by exact digest, kernel by executable
identity (a digest), never by a version string. -/
def proofReceipt : Shape := ⟨"ProofReceipt", [
  ("receipt_id", str), ("source_claim_ref", str), ("target_hash", digest), ("environment_id", str),
  ("kernel_identity", digest), ("proof_hash", digest), ("fidelity_mode", str), ("axiom_closure_hash", digest),
  ("issuer_identity", str), ("issued_at", str)], "F-RCP-FIELD-ABSENT", "F-RCP-IDENTIFIER-INEXACT"⟩

/-- `FailureCertificate` (§25.3): the fourteen fields. -/
def failureCertificate : Shape := ⟨"FailureCertificate", [
  ("certificate_id", str), ("failed_stage", str), ("subject_ref", str), ("failure_constructor", str),
  ("offending_ref_or_field", str), ("causal_refs", arr),
  ("retryability", oneOf ["Retryable", "NotRetryable", "RetryableWithDelta"]), ("scope", nonnull), ("budget_ref", str),
  ("partial_artifact_refs", arr), ("unresolved_obligation_refs", arr), ("diagnostic", str), ("producer_identity", str),
  ("trace_header", obj)], "F-RCP-FIELD-ABSENT", "F-RCP-CONSTRUCTOR-UNTYPED"⟩

/-- `PinnedEnvironment` (§25.4, `[GM-ART-049]`). -/
def pinnedEnvironment : Shape := ⟨"PinnedEnvironment", [
  ("environment_id", str), ("formal_language", str), ("prover_version", str), ("kernel_identity", digest),
  ("library_snapshot", str)], "F-RCP-FIELD-ABSENT", "F-RCP-IDENTIFIER-INEXACT"⟩

/-- `AxiomClosure` (§25.5, `[GM-ART-050]`). -/
def axiomClosure : Shape := ⟨"AxiomClosure", [
  ("environment_ref", str), ("root_declaration", str), ("dependency_closure_ref", str), ("axioms_found", arr),
  ("complete", bool)], "F-RCP-AXIOM-CLOSURE-ABSENT", "F-RCP-AXIOM-CLOSURE-ABSENT"⟩

/-- `ReplayManifest` (§25.5, `[GM-ART-051]`). -/
def replayManifest : Shape := ⟨"ReplayManifest", [
  ("artifacts", arr), ("tools", arr), ("configuration", nonnull), ("clocks", nonnull), ("randomness", nonnull),
  ("external_inputs", arr)], "F-RCP-UNREPLAYABLE", "F-RCP-UNREPLAYABLE"⟩

/-- `ReplayJudgment` (§25.5, `[GM-ART-052]`). -/
def replayJudgment : Shape := ⟨"ReplayJudgment", [
  ("manifest_ref", str), ("comparison_profile", str), ("outcome", oneOf ["MATCH", "DIVERGED"])],
  "F-RCP-UNREPLAYABLE", "F-RCP-UNREPLAYABLE"⟩

/-- `ReceiptUseBinding` (§25.2, `[GM-ART-037]`). -/
def receiptUse : Shape := ⟨"ReceiptUseBinding", [
  ("receipt_ref", str), ("world_ref", str), ("scope", nonnull), ("hypotheses", arr), ("fidelity_judgment_ref", str),
  ("dependency_closure_ref", str), ("intended_role", str)], "F-RCP-USE-WITHOUT-BINDING", "F-RCP-USE-WITHOUT-BINDING"⟩

/-- `FreshnessJudgment` (§25.6, `[GM-ART-054]`). -/
def freshnessJudgment : Shape := ⟨"FreshnessJudgment", [
  ("receipt_ref", str), ("assessment_epoch", str), ("dependency_closure_ref", str), ("judge", str)],
  "F-RCP-FIELD-ABSENT", "F-RCP-FIELD-ABSENT"⟩

/-- `EvidenceBundle` (§25.6, `[GM-ART-055]`). -/
def evidenceBundle : Shape := ⟨"EvidenceBundle", [
  ("theorem_card_ref", str), ("formal_task_ref", str), ("translation_witness_refs", arr),
  ("fidelity_judgment_refs", arr), ("receipt_refs", arr)], "F-RCP-FIELD-ABSENT", "F-RCP-FIELD-ABSENT"⟩

/-- An `E` statement's source binding (§25.6, `[GM-ART-057]`). -/
def sourceBinding : Shape := ⟨"SourceBinding", [
  ("source", str), ("edition", str), ("locator", str), ("hypotheses", arr), ("scope", nonnull)],
  "F-STS-E-WITHOUT-SOURCE", "F-STS-E-WITHOUT-SOURCE"⟩

/-- `RegistryEpochManifest` (§26.1). -/
def registryManifest : Shape := ⟨"RegistryEpochManifest", [
  ("manifest_id", str), ("registry_id", str), ("registry_kind", str), ("epoch_id", str),
  ("predecessor_epoch_ref", str), ("ordered_entry_refs", arr), ("schema_epoch_refs", arr), ("policy_ref", str),
  ("authority_identity", str), ("authority_epoch", str), ("root_digest", digest), ("delta_refs", arr),
  ("retraction_refs", arr), ("revocation_refs", arr), ("unresolved_conflicts", arr), ("trace_header", obj)],
  "F-REG-MANIFEST-INCOMPLETE", "F-REG-MANIFEST-INCOMPLETE"⟩

/-- `RegistryDelta` (§26.2, `[GM-ART-044]`). -/
def registryDelta : Shape := ⟨"RegistryDelta", [
  ("kind", oneOf ["Addition", "Supersession", "Retraction", "Revocation"]), ("subject_ref", str),
  ("compatibility_judgment", str)], "F-REG-JUDGMENT-ABSENT", "F-REG-REVOCATION-AS-SUPERSESSION"⟩

/-- `DependencyClosure` (§26.4). -/
def dependencyClosure : Shape := ⟨"DependencyClosure", [
  ("closure_id", str), ("root_record_refs", nonemptyArr), ("registry_epoch_refs", arr), ("nodes", arr),
  ("typed_dependency_edges", arr), ("typed_provenance_edges", arr), ("source_snapshot_refs", arr),
  ("strongly_connected_components", arr), ("external_roots", arr), ("traversal_policy_ref", str), ("bounds_ref", str),
  ("unresolved_refs", arr), ("cycle_disposition", str), ("closure_digest", digest), ("trace_header", obj)],
  "F-REG-CLOSURE-POLICY-ABSENT", "F-REG-CLOSURE-POLICY-ABSENT"⟩

/-- `Contradiction` (§26.7, `[GM-ART-071]`). -/
def contradiction : Shape := ⟨"Contradiction", [
  ("opposition_kind", str), ("common_world", str), ("hypotheses_compatible", bool), ("scope_intersection", arr),
  ("symbol_alignment", nonnull)], "F-REG-CONTRADICTION-UNTYPED", "F-REG-CONTRADICTION-UNTYPED"⟩

/-- `TransitionPolicy` (§27.3). -/
def transitionPolicy : Shape := ⟨"TransitionPolicy", [
  ("policy_id", str), ("epoch_id", str), ("transitions", arr), ("default", oneOf ["Refuse"])],
  "F-GAT-POLICY-ABSENT", "F-GAT-POLICY-ABSENT"⟩

/-- Every shape, by name: the dispatch table of the `judge` service. -/
def all : List Shape := [
  compiledTask, obstructionArtifact, planeAssignment, planeCrossingRefusal, authorityIdentity, theoremCard, formalTask,
  translationWitness, eventEnvelope, statusAssertion, dependencyAdmission, architectureFailure, promotionDossier,
  retractionRecord, rollbackBundle, rootValueRef, constitutionalBinding, successorRoot, independenceRecord,
  evaluationReport, independenceFailure, stateRecord, observation, abstentionRecord, uncertaintyRecord, typedFailure,
  failureBundle, selectiveEvaluation, envelope, traceHeader, provenanceEdge, world, candidateWorld,
  preservationProfile, worldMap, bridge, transportReceipt, scopeAndBound, assumptionClosure, supportJudgment,
  proofReceipt, failureCertificate, pinnedEnvironment, axiomClosure, replayManifest, replayJudgment, receiptUse,
  freshnessJudgment, evidenceBundle, sourceBinding, registryManifest, registryDelta, dependencyClosure, contradiction,
  transitionPolicy]

theorem all_names_distinct : (all.map (·.name)).Nodup := by decide

def find? (name : String) : Option Shape := all.find? (·.name == name)

end GaiMua.Shapes

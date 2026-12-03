module

public import GaiMua.Core.Discovery.RisingSea

/-!
# Chapter 74: the soundness of the rising-sea judgments

`GaiMua.RisingSea` holds the judgments of Chapter 74; this module states, for those that had no theorem, exactly what
an accepted judgment guarantees.

* `freezeSemantic_complete` (`[GM-RMD-018]`): the first freeze has every semantic field.
* `advance_succeeds` (`[GM-RMD-019]`): an admitted step departs from the recorded state and produces its successor; it
  edits nothing.
* `checkFrozen_sound` (`[GM-RMD-020]`): a step is admitted only while both recorded digests equal the recomputed ones.
* `assessProgress_sound` (`[GM-RMD-025]`): no aggregation; an undeclared non-progress component is refused; mixed
  directions are incomparable.
* `checkFixedPoint_sound` (`[GM-RMD-026]`): all six conditions, two rechecks, no shared assumption, nothing exiled.
* `checkClosure_sound` (`[GM-RMD-027]`–`[GM-RMD-029]`): every applicable ground, no activation, a benchmarked verdict or
  no measurable gain.
* `checkImport_sound` (`[GM-RMD-030]`): every material item has a disposition, and the spend is inherited.
-/

@[expose] public section

namespace GaiMua.RisingSea

open Finite

/-- **The first freeze is complete.** An accepted first freeze has every semantic field of the manifest. -/
@[gaimua_req "GM-RMD-018"]
theorem freezeSemantic_complete (m : Json) (d : String) (h : freezeSemantic m = .ok d) :
    ∀ k ∈ semanticFields, (m.get? k).isSome = true := by
  intro k hk
  unfold freezeSemantic at h
  split at h
  · cases h
  · rename_i hn
    have := List.find?_eq_none.mp hn k hk
    cases hm : m.get? k with
    | none => simp [hm] at this
    | some _ => rfl

/-- **A step succeeds, it does not edit.** An admitted step departs from the recorded state, the state it produces is
the step's successor, and the predecessor's obligations survive as carried ones. -/
@[gaimua_req "GM-RMD-019"]
theorem advance_succeeds (s : State) (st : Step) (s' : State) (h : advance s st = .ok s') :
    st.predecessor = s.digest ∧ s'.digest = st.successor ∧ s'.openObs = st.carried ++ st.opened := by
  unfold advance at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hc, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  simp only [Except.ok.injEq] at h
  subst h
  refine ⟨?_, rfl, rfl⟩
  simpa [chained] using need_ok hc

/-- **Both freezes hold.** A step is admitted only while both recorded digests equal those recomputed from the
manifest. -/
@[gaimua_req "GM-RMD-020"]
theorem checkFrozen_sound (m : Json) (h : checkFrozen m = .ok ()) :
    m.getStr? "semantic_manifest_digest" = some (semanticDigest m) ∧
      m.getStr? "manifest_record_digest" = some (recordDigest m) := by
  unfold checkFrozen at h
  split at h
  · rename_i s r hs hr
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1 h2
        exact ⟨by rw [hs, h1], by rw [hr, h2]⟩
  · cases h

/-- **Progress is a relation, not a score.** An accepted assessment aggregates nothing, reads no undeclared
non-progress component, and is incomparable whenever some component rose and another fell. -/
@[gaimua_req "GM-RMD-025"]
theorem assessProgress_sound (dl : List String) (cs : List (String × Rat × Rat)) (a : Bool) (p : Progress)
    (h : assessProgress dl cs a = .ok p) :
    a = false ∧ (∀ c ∈ cs, notProgress.contains c.1 = true → dl.contains c.1 = true) ∧
      ((cs.any fun c => c.2.1 < c.2.2) = true → (cs.any fun c => c.2.2 < c.2.1) = true → p = .incomparable) := by
  unfold assessProgress at h
  split at h
  · cases h
  · rename_i ha
    split at h
    · cases h
    · rename_i hn
      refine ⟨by simpa using ha, fun c hc hp => ?_, fun hu hd => ?_⟩
      · have := List.find?_eq_none.mp hn c hc
        simp_all
      · simp only [Except.ok.injEq] at h
        rw [← h]
        simp [hu, hd]

/-- **A bounded fixed point is earned.** All six conditions are met, two recheck receipts exist, the agreement rests
on no shared unchecked assumption, and no material pressure was moved to a successor. -/
@[gaimua_req "GM-RMD-026"]
theorem checkFixedPoint_sound (met : List String) (r : Nat) (sh : Bool) (ex : List String)
    (h : checkFixedPoint met r sh ex = .ok ()) :
    (∀ c ∈ fixedPointConditions, c ∈ met) ∧ 2 ≤ r ∧ sh = false ∧ ex = [] := by
  unfold checkFixedPoint at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · rename_i hr
      split at h
      · cases h
      · rename_i hs
        split at h
        · cases h
        · rename_i he
          refine ⟨fun c hc => by simpa using List.find?_eq_none.mp hn c hc, by omega, by simpa using hs, ?_⟩
          simpa using he

/-- **A closure suppresses nothing and activates nothing.** It lists every applicable ground, does not activate the
final world or language, and carries a verdict naming benchmark, scope and evidence, or no measurable gain. -/
@[gaimua_req "GM-RMD-027" "GM-RMD-028" "GM-RMD-029"]
theorem checkClosure_sound (rq ls : List String) (v : Json) (a : Bool) (h : checkClosure rq ls v a = .ok ()) :
    (∀ g ∈ rq, g ∈ ls) ∧ a = false ∧
      (v = .str "NoMeasurableGain" ∨ ["benchmark", "scope", "evidence"].all (fun k => (v.get? k).isSome) = true) := by
  refine ⟨closure_grounds rq ls v a h, ?_, ?_⟩ <;> unfold checkClosure at h <;> split at h
  · cases h
  · split at h
    · cases h
    · rename_i ha; simpa using ha
  · cases h
  · split at h
    · cases h
    · split at h
      · exact .inl rfl
      · split at h
        · rename_i hk; exact .inr hk
        · cases h

/-- **Silence is not inheritance.** Every material item of an accepted import map has a registered disposition, and
the successor inherits at least the attributable expenditure. -/
@[gaimua_req "GM-RMD-030"]
theorem checkImport_sound (mat : List String) (im : List (String × String)) (sb inh : Nat)
    (h : checkImport mat im sb inh = .ok ()) :
    (∀ i ∈ mat, ∃ d, im.lookup i = some d) ∧ sb ≤ inh := by
  unfold checkImport at h
  simp only at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · rename_i hi
      refine ⟨fun i hi' => ?_, by omega⟩
      have := List.find?_eq_none.mp hn i hi'
      cases hl : im.lookup i with
      | none => simp [hl] at this
      | some d => exact ⟨d, rfl⟩

end GaiMua.RisingSea

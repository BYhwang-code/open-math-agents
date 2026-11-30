import OMAStatements.S_mo_472243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472243.main := by
  intro _ _ _ S ⟨x0, hx0⟩ ⟨b, hb⟩ _
  obtain ⟨q0, hq0⟩ := b.hasHi
  obtain ⟨p0, hp0⟩ := x0.hasLo
  refine ⟨{ lo := fun q => ∃ x, S x ∧ x.lo q
            hi := fun q => ∃ p, p < q ∧ ∀ x, S x → x.hi p
            hasLo := ⟨p0, x0, hx0, hp0⟩
            hasHi := ⟨q0 + 1, q0, by linarith, fun x hx => (hb x hx).2 q0 hq0⟩
            down := fun {p q} hpq ⟨x, hx, hl⟩ => ⟨x, hx, x.down hpq hl⟩
            up := fun {p q} hpq ⟨r, hr, h⟩ => ⟨r, lt_trans hr hpq, h⟩
            roundLo := fun {p} ⟨x, hx, hl⟩ =>
              let ⟨q, hq, hl'⟩ := x.roundLo hl
              ⟨q, hq, x, hx, hl'⟩
            roundHi := fun {q} ⟨r, hr, h⟩ => ⟨(r + q) / 2, by linarith, r, by linarith, h⟩
            sep := fun {p q} ⟨x, hx, hl⟩ ⟨r, hr, h⟩ => lt_trans (x.sep hl (h x hx)) hr
            located := fun {p q} hpq => by
              by_cases h : ∃ x, S x ∧ x.lo p
              · exact Or.inl h
              · right
                refine ⟨(p + q) / 2, by linarith, fun x hx => ?_⟩
                rcases x.located (show p < (p + q) / 2 by linarith) with hl | hh
                · exact absurd ⟨x, hx, hl⟩ h
                · exact hh }, ?_, ?_⟩
  · intro x hx
    exact ⟨fun q hq => ⟨x, hx, hq⟩, fun q ⟨r, hr, h⟩ => x.up hr (h x hx)⟩
  · intro q hq
    exact hq

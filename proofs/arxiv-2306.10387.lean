import OMAStatements.S_arxiv_2306_10387
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2306_10387.main) := by
  intro h
  obtain ⟨⟨N, -, F, ⟨A, -, -, -, hinj⟩, hcard⟩, -⟩ := h 0 3 (by norm_num)
  have hle : F.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro X hX Y hY
    apply hinj X hX Y hY
    simp [OMA.S_arxiv_2306_10387.Base]
  omega

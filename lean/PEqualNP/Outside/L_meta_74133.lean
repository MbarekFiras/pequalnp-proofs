import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74133
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [14, 10]⟩, ⟨.and, [17, 12]⟩, ⟨.and, [18, 11]⟩, ⟨.and, [15, 8]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [19, 21]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [25, 26]⟩], 27⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_74133

theorem PEqualNP.Outside.L_meta_74133 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983819 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74133.witness, PEqualNP.Outside.L_meta_74133.mono, by decide +kernel, by decide +kernel, by decide +kernel⟩

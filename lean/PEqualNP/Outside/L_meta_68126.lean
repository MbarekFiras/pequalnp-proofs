import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_68126
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or,[2,5]⟩, ⟨.or,[9,11]⟩, ⟨.or,[6,8]⟩,
  ⟨.or,[13,14]⟩, ⟨.or,[6,7]⟩, ⟨.or,[16,11]⟩, ⟨.and,[0,15]⟩,
  ⟨.and,[1,10]⟩, ⟨.and,[12,17]⟩, ⟨.and,[3,13]⟩, ⟨.and,[4,16]⟩,
  ⟨.or,[18,19]⟩, ⟨.or,[20,21]⟩, ⟨.or,[23,24]⟩, ⟨.or,[25,22]⟩], 26⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_fifteen : ∃ C : Circuit,
  Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 15 ∧
  Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37641925677 (6 * i.val + j.val)) C := by
  exact ⟨witness, mono, by decide +kernel, by decide +kernel, by decide +kernel⟩
end PEqualNP.Outside.L_meta_68126

theorem PEqualNP.Outside.L_meta_68126 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37641925677 (6 * i.val + j.val)) C) := by
  obtain ⟨C, mono, back, size, computes⟩ := PEqualNP.Outside.L_meta_68126.witness_fifteen
  exact ⟨C, mono, back, by omega, computes⟩

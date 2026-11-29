import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_69238
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def witness : Circuit := ⟨[⟨.or,[7,8]⟩, ⟨.or,[12,9]⟩, ⟨.and,[0,13]⟩,
  ⟨.or,[7,10]⟩, ⟨.and,[1,15]⟩, ⟨.or,[2,3]⟩, ⟨.or,[9,10]⟩,
  ⟨.and,[17,18]⟩, ⟨.or,[7,11]⟩, ⟨.and,[4,20]⟩, ⟨.or,[6,11]⟩,
  ⟨.or,[13,22]⟩, ⟨.and,[5,23]⟩, ⟨.or,[14,16]⟩, ⟨.or,[19,21]⟩,
  ⟨.or,[25,26]⟩, ⟨.or,[27,24]⟩], 28⟩

theorem mono : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_seventeen : ∃ C : Circuit,
  Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ 17 ∧
  Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51042681998 (6 * i.val + j.val)) C := by
  exact ⟨witness, mono, by decide +kernel, by decide +kernel, by decide +kernel⟩
end PEqualNP.Outside.L_meta_69238

theorem PEqualNP.Outside.L_meta_69238 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51042681998 (6 * i.val + j.val)) C) := by
  obtain ⟨C, mono, back, size, computes⟩ := PEqualNP.Outside.L_meta_69238.witness_seventeen
  exact ⟨C, mono, back, by omega, computes⟩

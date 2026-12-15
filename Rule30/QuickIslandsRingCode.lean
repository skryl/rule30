import Rule30.QuickIslandsRingEdit

/-! A uniform effective encoding for any finite instruction
compiler. The two periodic tails are fixed across all inputs. -/
namespace Rule30.Quick.Islands.Ring

abbrev Tape := List Bool

def origin (p : Script) : Int := 1-↑(patch p)

def encoding (f : Tape → Script) : Encoding where
  left := ⟨List.ofFn fun i : Fin 816 => background i.val,by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start w := origin (f w)
  data w := List.ofFn fun i : Fin (patch (f w)+10) => initial (f w) (origin (f w)+↑i.val)

theorem western (p : Script) (j : Nat) :
    initial p (-↑(j+patch p))=background j := by
  rw [initial,Decade.west]
  exact joined p j

theorem eastern (p : Script) (j : Nat) :
    initial p (1+↑j)=(0x2a8:Nat).testBit j := by rw [initial,Decade.east,sample];rfl

set_option maxRecDepth 5000 in
theorem encoded (f : Tape → Script) (w : Tape) : (encoding f).row w=initial (f w) := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<origin (f w)
  · rw [if_pos (show i<(encoding f).start w from lo)]
    let j := (origin (f w)-i-1).toNat
    have h : (encoding f).left.read ((encoding f).start w-i-1).toNat=background j := by
      simp only [encoding,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact read_mod j
    rw [h,show i= -↑(j+patch (f w)) by unfold j;unfold origin at *;omega,western]
  rw [if_neg (show ¬i<(encoding f).start w from lo)]
  have l : ((encoding f).data w).length=patch (f w)+10 := by simp only [encoding,List.length_ofFn]
  have s : (encoding f).start w=origin (f w) := rfl
  dsimp only
  split
  · simp only [encoding,List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin (f w)+↑(i-origin (f w)).toNat=i by omega]
  next h =>
    rw [l,s] at h
    obtain ⟨j,rfl,a⟩ : ∃ j : Nat,i=1+↑j ∧ 10≤j := by
      unfold origin at lo h
      exact ⟨(i-1).toNat,by omega,by omega⟩
    rw [eastern,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x2a8<2^10)
      (Nat.pow_le_pow_right (by decide) a))]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem compiler (f : Tape → Script) (w : Tape) (t : Nat) :
    watch.fires (run ((encoding f).row w) t) ↔ event (f w) false t := by
  rw [encoded]
  exact exact (load _) _

end Rule30.Quick.Islands.Ring

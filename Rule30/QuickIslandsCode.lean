import Rule30.QuickIslandsTime

/-! Both variants are finite effective encodings with exactly
the same left and right periods for all tapes. -/
namespace Rule30.Quick.Islands.Tag
open Lifetime (background)

def Layout.plan (d : Layout) (w : Tape) : Plan := match d with
  | .compact => load w
  | .apart => spread (load w)

def Layout.seat (d : Layout) (i : Nat) := match d with
  | .compact => i
  | .apart => slot i

def Layout.margin (d : Layout) (w : Tape) := width (d.seat (last w)+1)
def Layout.start (d : Layout) (w : Tape) : Int := 1-↑(d.margin w)

def Layout.code (d : Layout) : Encoding where
  left := ⟨List.ofFn fun i : Fin 2145 => background i.val,by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start := d.start
  data w := List.ofFn fun i : Fin (d.margin w+10) => d.install w (d.start w+↑i.val)

variable (d : Layout) (w : Tape)

theorem Layout.same_row : d.install w=row (d.plan w) (seed false) := by cases d <;> rfl

theorem Layout.terminal (j : Nat) (l : d.seat (last w)<j) : d.plan w j=blank := by
  cases d
  · exact beyond l
  exact after_last _ (last w) (fun _ h => beyond h) j l

theorem Layout.western (j : Nat) : d.install w (-↑(j+d.margin w))=background j := by
  rw [d.same_row,row,Decade.west]
  exact settled _ 0 (d.seat (last w)+1) (fun k h => d.terminal w k (by omega)) j

theorem Layout.east (j : Nat) : d.install w (1+↑j)=(0x2a8:Nat).testBit j := by
  rw [d.same_row,row,Decade.east,sample];rfl

set_option maxRecDepth 5000 in
theorem Layout.encoding : d.code.row w=d.install w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<d.start w
  · rw [if_pos (show i<d.code.start w from lo)]
    let j := (d.start w-i-1).toNat
    have h : d.code.left.read (d.code.start w-i-1).toNat=background j := by
      simp only [Layout.code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact Lifetime.background_mod j
    rw [h,show i= -↑(j+d.margin w) by unfold j;unfold Layout.start at *;omega,d.western]
  rw [if_neg (show ¬i<d.code.start w from lo)]
  have l : (d.code.data w).length=d.margin w+10 := by simp only [Layout.code,List.length_ofFn]
  have s : d.code.start w=d.start w := rfl
  dsimp only
  split
  · simp only [Layout.code,List.get_eq_getElem,List.getElem_ofFn]
    rw [show d.start w+↑(i-d.start w).toNat=i by omega]
  next h =>
    rw [l,s] at h
    obtain ⟨j,rfl,a⟩ : ∃ j : Nat,i=1+↑j ∧ 10≤j := by
      unfold Layout.start at lo h
      exact ⟨(i-1).toNat,by omega,by omega⟩
    rw [d.east,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x2a8<2^10)
      (Nat.pow_le_pow_right (by decide) a))]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem Layout.incoming (j : Nat) :
    run (d.install w) (240*d.seat j+11) 0=(!(load w j).first) := by
  rw [d.same_row,arrival (placed _ _)]
  cases d
  · rfl
  rw [Layout.plan,Layout.seat,live]

theorem Layout.unique {v : Tape} (h : d.install w=d.install v) : w=v := by
  have first (i : Nat) : (load w i).first=(load v i).first := by
    have a := d.incoming w i
    rw [h,d.incoming] at a
    exact (Bool.not_inj a).symm
  have e (a b : Tape) (g : ∀ i,(load a i).first=(load b i).first) : last a≤last b := by
    by_cases l : last a≤last b
    · exact l
    have z := g (last a)
    rw [finish,beyond (by omega : last b<last a)] at z
    contradiction
  have l := e w v first
  have r := e v w (fun i => (first i).symm)
  unfold last at l r
  have len : w.length=v.length := by omega
  apply List.ext_getElem len
  intro i a b
  have z := first (location w i)
  rw [data a, show location w i=location v i by simp [location,secondSlot,thirdSlot,len],
      data b] at z
  simpa [bit,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] using z

end Rule30.Quick.Islands.Tag

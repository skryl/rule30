import Rule30.CompassBellCrestDialRun

/-!
The command tape ends at site 0. Sites 1 through 13 hold a
locked register with a fresh one. Each archived bit has its own
continuation marker. An alternating exterior follows the archive.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial
open Pulse (Word)
open Watched.Control (width base wall wall_read)

def stop (m : Nat) := 16+2*m
def raw (u : Stream) (w : Word) (j : Int) : Bool :=
  if j<14 then finite u 53 j else
  if j<14+2*↑w.length then
    if j%2=1 then true else w[(j-14).toNat/2]?.getD false
  else false

def code (f : Word → Stream) : Encoding where
  left := wall
  right := Scope.right
  start w := base (plan (f w))
  data w := List.ofFn fun i : Fin (width (plan (f w))+stop w.length-1) =>
    raw (f w) w (base (plan (f w))+↑i.val)

def board (u : Stream) (w : Word) := (code (fun _ => u)).row w

theorem encoded (f : Word → Stream) (w : Word) : (code f).row w=board (f w) w := rfl

theorem span (u : Stream) : (Watched.Control.plan (plan u)).length=400*u.length+60 := by
  have h : Aperture.Digits.Xor.Valid (u.map bundle) := by
    intro a l
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp l
    exact Nat.le_refl 4
  have r : Aperture.Digits.Xor.duration (u.map bundle)=4*u.length := by
    clear h
    induction u with
    | nil => rfl
    | cons z u ih =>
      rw [List.map_cons,Aperture.Digits.Xor.cons,ih,List.length_cons]
      change 4+4*u.length=4*(u.length+1)
      omega
  rw [plan,Aperture.Digits.Xor.length _ h,r];omega

theorem space (u : Stream) : width (plan u)=6200*u.length+930 := by
  rw [width,Watched.Control.span,span]
  omega

theorem budget (f : Word → Stream) (w : Word) :
    (code f).left.bits.length=155 ∧ (code f).right.bits.length=2 ∧
    (code f).start w= -929-6200*↑(f w).length ∧
    ((code f).data w).length=945+6200*(f w).length+2*w.length := by
  refine ⟨by simp only [code,wall,List.length_ofFn],rfl,?_,?_⟩
  · rw [code];dsimp only [base];rw [space];omega
  simp only [code,List.length_ofFn,stop,space];omega

theorem agrees (u : Stream) (w : Word) (j : Int) (l : j<↑(stop w.length)) :
    board u w j=raw u w j := by
  have p : base (plan u)=1-↑(width (plan u)) := rfl
  rw [board,Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    have b : (Watched.Control.plan (plan u)).length%2=0 := by rw [span];omega
    obtain ⟨k,rfl⟩ : ∃ k : Nat,j= -↑(k+width (plan u)) :=
      ⟨(-j).toNat-width (plan u),by omega⟩
    rw [raw,if_pos (by omega),finite,Watched.Control.input,Watched.Control.launch,
      Watched.Control.left,wall_read,show
        (base (plan u)- -↑(k+width (plan u))-1).toNat=k by omega]
    exact (Watched.Control.fixed _ b k).symm
  rw [dif_pos (by rw [List.length_ofFn];omega)]
  simp only [List.get_eq_getElem,List.getElem_ofFn,
    show base (plan u)+↑(j-base (plan u)).toNat=j by omega]

theorem suffix (u : Stream) (w : Word) : Scope.Alt (board u w) (stop w.length) := by
  have p : base (plan u)=1-↑(width (plan u)) := rfl
  have v : 16≤stop w.length := by unfold stop;omega
  have eq (j : Int) (h : ↑(stop w.length)≤j) :
      board u w j=Scope.right.read (j-↑(stop w.length)).toNat := by
    rw [board,Encoding.row]
    dsimp only [code]
    rw [if_neg (by omega),dif_neg (by rw [List.length_ofFn];omega),List.length_ofFn,
      show (j-base (plan u)).toNat-(width (plan u)+stop w.length-1)=
        (j-↑(stop w.length)).toNat by omega]
  have r (k : Nat) : Scope.right.read k=decide (k%2=0) := by
    have e : ∀ i : Fin 2,[true,false].get i=decide (i.val=0) := by decide
    exact e ⟨k%2,by omega⟩
  intro j l
  rw [eq j l,eq _ (by omega),r,r]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Dial

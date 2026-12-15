import Rule30.DoubleLiveLadderAdvance

/-!
Any finite connection between the period-155 Decade tail and a
blank right half supplies the entire ladder. Two moving ticks
rotate this tail by 29. Its odd period prevents a global dyadic
return. A 310-tick strobe fixes the tail itself.
-/
namespace Rule30.Two.Ladder
open Rotor.Front.Pair.Compass
open Ruler (frame front same add)
open Transit.Front (Rays)

def tile : Nat := 0x6746fd639a036afbd4978ed6c51beeaf2cbc355
def wall (d : Int) : Row := fun j => tile.testBit ((d-j)%155).toNat

set_option maxHeartbeats 3000000 in
theorem packed (j : Fin 155) : tile.testBit j.val=Quick.Decade.ground 0 j.val := by
  decide +revert +kernel

theorem wall_at (d : Int) (j : Nat) : wall d (d-j)=Quick.Decade.ground 0 j := by
  rw [wall,show ((d-(d-↑j))%155).toNat=j%155 by omega,← Four.Signed.tape.bit]
  simp only [Four.Signed.tape,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  exact packed ⟨j%155,by omega⟩

private theorem phase (d j : Int) (t : Nat) :
    frame (wall d) t j=frame (wall ((d-j)%155)) t 0 := by
  suffices ∀ s, run (wall d) t (j+s)=run (wall ((d-j)%155)) t s by
    rw [frame,frame,this,Int.zero_add]
  induction t with
  | zero =>
    intro s
    simp only [run,wall]
    congr 2
    omega
  | succ t ih =>
    intro s
    rw [run,run,Rule30.step,Rule30.step,Int.add_sub_assoc,Int.add_assoc,ih,ih,ih]

private theorem jump (i : Fin 155) :
    frame (wall i.val) 2 0=wall (↑i.val+29) 0 := by decide +revert +kernel

theorem shift (d : Int) : frame (wall d) 2=wall (d+29) := by
  funext i
  let v : Fin 155 := ⟨((d-i)%155).toNat,by omega⟩
  rw [phase,show (d-i)%155=↑v.val by unfold v;dsimp;omega,jump]
  rw [wall,wall]
  congr 2
  unfold v;dsimp;omega

theorem wall_step (d : Int) (n : Nat) : frame (wall d) (2*n)=wall (d+29*↑n) := by
  induction n with
  | zero => simp [Ruler.origin]
  | succ n ih =>
    rw [Nat.mul_succ,add,ih,shift,show d+29*↑n+29=d+29*↑(n+1:Nat) by omega]

theorem wall_return (d : Int) (k : Nat) : beat (wall d) k=wall d := by
  rw [beat,show 310*k=2*(155*k) by omega,wall_step]
  funext j
  rw [wall,wall]
  congr 2
  omega

private theorem unique (i : Fin 155)
    (h : ∀ j : Fin 10, tile.testBit ((i.val+j.val)%155)=tile.testBit j.val) :
    i.val=0 := by decide +revert +kernel

structure Tail (x : Row) (d : Int) : Prop where
  west : ∀ j≤d, x j=wall d j
  dark : ∀ j>0, x j=false

variable {x : Row} {d : Int}

theorem Tail.west_at (h : Tail x d) (t : Nat) (j : Int) (l : j+2*↑t≤d) :
    frame x t j=frame (wall d) t j :=
  light_cone (fun k _ b => h.west k (by omega))

private theorem nonzero (i : Nat) : P i%5≠0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [P,Nat.pow_succ,Nat.mul_mod]
    unfold P at ih
    have l := Nat.mod_lt (2^i) (by decide : 0<5)
    omega

theorem Tail.no_return (h : Tail x d) (i : Nat) : frame x (2*P i)≠x := by
  intro eq
  let m := P i
  let s : Fin 155 := ⟨((29*↑m:Int)%155).toNat,by omega⟩
  have g : s.val=0 := by
    apply unique
    intro k
    let j := d-155*(2*↑m)-↑k.val
    have t := h.west_at (2*m) j (by unfold j;omega)
    rw [eq,h.west j (by unfold j;omega),wall_step,wall,wall,
      show ((d-j)%155).toNat=k.val by unfold j;omega,
      show ((d+29*↑m-j)%155).toNat=(s.val+k.val)%155 by unfold j s;dsimp;omega] at t
    exact t.symm
  have p := nonzero i
  unfold s m at g
  dsimp at g
  omega

private theorem odd_repeat {u : Nat} {a : Int} (h : Rightmost (frame x u) x a) (m : Nat) :
    Rightmost (frame x (u*(2*m+1))) x a := by
  have twice : ∀ j≥a, frame x (u+u) j=x j := by
    intro j l
    rw [add]
    have z := front h u
    by_cases e : a=j
    · subst j
      exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ z.1 h.1
    exact (z.2 _ (by omega)).trans (h.2 _ (by omega))
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [show u*(2*(m+1)+1)=u+u+u*(2*m+1) by
      rw [show 2*(m+1)+1=2+(2*m+1) by omega,Nat.mul_add,Nat.mul_two],add]
    have g := same twice (u*(2*m+1))
    exact ⟨by rw [g a (Int.le_refl _)];exact ih.1,fun j b => (g _ (by omega)).trans (ih.2 j b)⟩

theorem Tail.rays (h : Tail x d) : ∃ r, Rays x 310 r := by
  have a (i : Nat) : ∃ j, Rightmost (frame x (310*2^i)) x j := by
    obtain ⟨j,v⟩ := exists_rightmost (r:=0) (h.no_return i)
      (fun j b => ((Pulse.dark h.dark _).2 j b).trans (h.dark j b).symm)
    rw [show 310*2^i=2*P i*(2*77+1) by unfold P;omega]
    exact ⟨j,odd_repeat v 77⟩
  exact ⟨fun i => Classical.choose (a i),fun i => Classical.choose_spec (a i)⟩

theorem Tail.field (h : Tail x d) : ∃ r, Field r x := by
  obtain ⟨r,v⟩ := h.rays
  refine ⟨r,v,?_⟩
  intro m
  refine ⟨(r 0-d).toNat+620*m,?_⟩
  intro i a k b
  have q := v.upper i
  have u := h.west_at (310*k) (r i) (by omega)
  change beat x k _=beat (wall d) k _ at u
  rw [u,wall_return,h.west _ (by omega)]

end Rule30.Two.Ladder

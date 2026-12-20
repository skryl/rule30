import Rule30.LampStopBankDualTape

/-!
Clearing any displayed surviving marker changes precisely the
second decision. The first branch is the same on both paths.
No later correction, alarm forcing, or source evaluation is
part of the experiment.
-/
namespace Rule30.LampStop.Bank.Dual
open TrackSpool
open TrackSpool.Duo (Action advance)
open TrackSpool.Duo.Twins
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2800000

def altered (x : Row) (m j : Nat) := trial x m (2*j) (m-(2*j+1))

theorem split (d keep : Bool) (u : Twin.Bank) (j : Nat) (r : j<u.length) :
    ∃ a b h,front d keep u=a++load h::b ∧ a.length=2*j := by
  induction u generalizing j with
  | nil => simp at r
  | cons t u ih =>
    rw [front,List.flatMap_cons,←front]
    cases j with
    | zero => exact ⟨[],add (Twin.hit d t) keep::front d keep u,Twin.hit d t,rfl,rfl⟩
    | succ j =>
      rw [List.length_cons] at r
      obtain ⟨a,b,h,e,k⟩ := ih j (by omega)
      refine ⟨block d keep t++a,b,h,?_,?_⟩
      · rw [e,List.append_assoc]
      rw [List.length_append,k,show (block d keep t).length=2 from rfl];omega

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n)) {u v : Twin.Bank}
  {x : Row} (e : Ready p s.pc u v x)
  (a : Twin.Fit s u) (b : Twin.Fit s v) (l : ¬Two.stopped p s)
  (j : Nat) (r : j<u.length) (lit : raw x (count u v) j=true)
include e r lit

theorem impact :
    let m := count u v
    let y := altered x m j
    let g := scan zero (front (Twin.axis (p s.pc)) (keep p s.pc) u)
    let q := scan zero (slots p s.pc u v)
    observed y m (2*u.length) (v.length+1)=Pair.changed g ∧
    (g.lo=false → y (High.tick (2*u.length)) (High.site m (v.length+1))=(!g.hi)) ∧
    observed y m m 0=Pair.changed q ∧
    (∀t,detector.fires (y t) ↔ t=date m ∧ Pair.stop p s.pc (Pair.changed q)=true) := by
  let f := Pair.stop p s.pc
  let w := tail p s.pc v
  obtain ⟨head,mid,d,eq,len⟩ := split (Twin.axis (p s.pc)) (keep p s.pc) u j r
  have all : head++load d::(mid++w)=slots p s.pc u v := by
    rw [slots,eq,List.append_assoc,List.cons_append]
  have data : ∀i<cut (head++load d::(mid++w)).length,
      x i=Bank.board zero (head++load d::(mid++w)) f i := by
    rw [all,width];exact e
  have size : (head++load d::(mid++w)).length=count u v := by rw [all,width]
  have lw : w.length=v.length+1 := by simp [w,tail,Pair.back]
  have lh : head.length+1+mid.length=2*u.length := by
    have g := length (Twin.axis (p s.pc)) (keep p s.pc) u
    rw [eq,List.length_append,List.length_cons] at g
    omega
  have lm : (mid++w).length=count u v-(2*j+1) := by
    rw [List.length_append,List.length_cons] at size;omega
  have hit : run x (tick head.length) (site (head++load d::(mid++w)).length (mid++w).length)=true :=
    by rw [len,size,lm];exact lit
  have pre := downstream head mid f d w data hit
  have bell := fires head (mid++w) f d data hit
  have last := downstream head (mid++w) f d [] (x:=x)
    (by rw [List.append_nil];exact data) (by rw [List.append_nil];exact hit)
  have total : head.length+1+(mid++w).length=count u v := by
    rw [List.length_append,List.length_cons] at size;omega
  dsimp only at pre last
  rw [size,lh,lm,lw,len,←eq] at pre
  rw [List.append_nil,size,total,lm,len,all] at last
  simp only [size,lm,len,all,width] at bell
  exact ⟨pre.1,pre.2,last.1,bell⟩

include a b l

theorem cause :
    let m := count u v
    let y := altered x m j
    (∀i,y (tick (2*j)) i≠run x (tick (2*j)) i ↔ i=site m (m-(2*j+1))) ∧
    Pair.read x m=Pair.pairValue p s ∧
    observed y m m 0=Pair.changed (Pair.pairValue p s) ∧
    (∀t,detector.fires (run x t) ↔ t=date m ∧ Two.stopped p (Two.step p (Two.step p s))) ∧
    (∀t,detector.fires (y t) ↔
      t=date m ∧ Pair.stop p s.pc (Pair.changed (Pair.pairValue p s))=true) := by
  obtain ⟨_,_,g,t⟩ := impact p s e j r lit
  rw [outcome p s a b l] at g t
  obtain ⟨z,_,k⟩ := result p s e a b l
  exact ⟨only _ _ _ _,z,g,k,t⟩

end Rule30.LampStop.Bank.Dual

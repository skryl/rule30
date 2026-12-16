import Rule30.CanalBallotRepairTag

/-! A finite list describes successful diagnostics. After that either
both ports agree, or a first empty tape occurs at the selected round.
There is no time limit on subsequent observations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
open Meter.Thirteen
set_option Elab.async false

def trial (x : Row) (d : Int) (l : List Bool) (u v : Bool) (t : Nat) :=
  if t<641 then run x t else series u v l (run x 641) (d-164) (t-641)

def Empty (y : Nat → Row) (d : Int) (k : Nat) := read y d k=[]

variable {x : Row} {d : Int} {u v : Bool} {l : List Bool} {n k i : Nat}

theorem inside (x : Row) (d : Int) (l : List Bool) (u v : Bool) (i : Nat) :
    trial x d l u v (641+i)=series u v l (run x 641) (d-164) i := by
  rw [trial,if_neg (by omega),Nat.add_sub_cancel_left]

theorem original (x : Row) (d : Int) (n : Nat) :
    trial x d (List.replicate n false) false false=run x := by
  funext t
  rw [trial,ordinary,←run_add]
  split
  · rfl
  rw [show 641+(t-641)=t by omega]

theorem Ready.follow (h : Ready x d) (u : Bool) (a : l.length<n) :
    Show (series u u l x d) (d-82*↑n) (258*n) false false := by
  obtain ⟨z,r,_,q⟩ := h.resume u u l
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show l.length+1≤n by omega)
  have b := (r.repeat u).2.forever m
  have f (i : Nat) :
      series u u l x d (258*(l.length+1+m)+i)=
      run (path z (d-82*↑l.length) u u 258) (258*m+i) := by
    rw [show 258*(l.length+1+m)+i=258*l.length+(96+(162+(258*m+i))) by omega,q,
      later,show 258=96+162 by decide,later,run_add]
  unfold Show
  rw [show 258*(l.length+1+m)=258*(l.length+1+m)+0 by rfl, f 0,
    Nat.add_zero,Nat.add_zero,f 20,f 96,
    show d-82*↑(l.length+1+m:Nat)=d-82*↑l.length-82-82*↑m by omega]
  exact b

theorem Seed.round (h : Seed x d false) (u v : Bool) (l : List Bool) (n : Nat)
    (a : n≤l.length ∨ u=v) :
    Show (trial x d l u v) (d-164-82*↑n) (641+258*n)
      (if n≤l.length then l[n]?.getD u else false)
      (if n≤l.length then l[n]?.getD v else false) := by
  unfold Show
  rw [Nat.add_assoc,Nat.add_assoc,inside,inside,inside]
  by_cases e : n≤l.length
  · rw [if_pos e,if_pos e]
    exact h.inlet.tapes u v e
  rw [if_neg e,if_neg e,a.resolve_left e]
  exact h.inlet.follow v (by omega)

theorem Seed.before (h : Seed x d false) (u v : Bool) (l : List Bool)
    (a : k<11+3*l.length ∨ u=v) : ¬Empty (trial x d l u v) d k := by
  unfold Empty
  by_cases g : k≤8
  · have e : date k<641 := by unfold date;split <;> first | omega | split <;> omega
    have r := h.display k (.inl (by omega))
    rw [read,trial,if_pos e,←read,r]
    exact Cycle.early _ _ (by omega)
  let n := (k-9)/3
  have q : n≤l.length ∨ u=v := by
    rcases a with r|r
    · left;unfold n;omega
    exact .inr r
  have b := h.round u v l n q
  obtain ⟨i,j,r⟩ := readings d _ _ b
  rcases show k=9+3*n ∨ k=10+3*n ∨ k=11+3*n by unfold n;omega with e|e|e
  · rw [e,i]
    simp [Cycle.solo,Cycle.pair,ite_eq_left_iff]
    split <;> simp
  · rw [e,j];simp
  rw [e,r]
  by_cases m : u=v
  · rw [m,if_pos rfl];decide
  have z := a.resolve_right m
  have y : n<l.length := by omega
  rw [List.getElem?_eq_getElem y,if_pos (by simp)]
  decide

theorem Seed.empty (h : Seed x d false) (u : Bool) (l : List Bool) :
    FirstAt (Empty (trial x d l u (!u)) d) (11+3*l.length) := by
  have q := (readings d _ _ (h.round u (!u) l l.length (.inl (by omega)))).2.2
  refine ⟨?_,fun _ a => h.before _ _ _ (.inl a)⟩
  unfold Empty
  rw [q]
  rw [List.getElem?_eq_none (by omega)]
  cases u <;> simp

theorem Seed.silent (h : Seed x d false) (u : Bool) (l : List Bool) (k i : Nat) :
    ¬hit (trial x d l u (!u) i) (d-164-82*↑l.length-41*↑k) := by
  by_cases a : i<641
  · rw [trial,if_pos a,show d-164-82*↑l.length-41*↑k=d-164-41*↑(2*l.length+k:Nat) by omega]
    exact h.prior _ _ a
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [inside]
  exact h.inlet.negative u l k t

theorem Seed.arrival (h : Seed x d false) (u : Bool) (l : List Bool) (k : Nat) :
    let y := trial x d l u u
    let s := d-164-82*↑l.length-41*↑k
    let t := 737+258*l.length+129*k
    FirstAt (fun i => hit (y i) s) t ∧ Pulse (y t) s ∧ ∀i,y (t+i)=run (y t) i := by
  obtain ⟨⟨a,r⟩,b,c⟩ := h.inlet.positive u l k
  dsimp only [FirstAt]
  rw [show 737+258*l.length+129*k=641+(258*l.length+96+129*k) by omega,inside]
  refine ⟨⟨a,?_⟩,b,fun i => by rw [Nat.add_assoc,inside,c]⟩
  intro i f
  by_cases e : i<641
  · rw [trial,if_pos e,show d-164-82*↑l.length-41*↑k=d-164-41*↑(2*l.length+k:Nat) by omega]
    exact h.prior _ _ e
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [inside]
  exact r _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair

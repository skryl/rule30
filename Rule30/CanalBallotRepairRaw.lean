import Rule30.CanalBallotRepairTrial

/-! Both one-bit diagnostics are literally single changes in the
ordinary orbit. The same seed admits either one after any number
of rounds. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
open Meter.Thirteen (FirstAt)
set_option Elab.async false

def intervene (x : Row) (t : Nat) (j : Int) (i : Nat) : Row :=
  if i<t then run x i else run (Gate.switch (run x t) j true) (i-t)

def lag (u : Bool) : Nat := if u then 0 else 20
def port (u : Bool) : Int := if u then 26 else 19

def changed (x : Row) (d : Int) (n : Nat) (u : Bool) :=
  intervene x (641+258*n+lag u) (d-164-82*↑n+port u)

theorem prepend (x : Row) (s t : Nat) (j : Int) (i : Nat) :
    (if i<s then run x i else intervene (run x s) t j (i-s)) =
      intervene x (s+t) j i := by
  unfold intervene
  by_cases a : i<s
  · rw [if_pos a,if_pos (by omega)]
  rw [if_neg a,←run_add,←run_add,show s+(i-s)=i by omega]
  simp only [show i-s<t ↔ i<s+t by omega,show i-s-t=i-(s+t) by omega]

theorem oneChange (x : Row) (d : Int) (u : Bool) :
    path x d u (!u) = intervene x (lag u) (d+port u) := by
  cases u
  · funext i
    simp [path,lastRow,firstRow,Gate.ordinary,intervene,lag,port]
  funext i
  simp [path,lastRow,firstRow,Gate.ordinary,intervene,lag,port,←run_add]
  split
  · rfl
  rw [show 20+(i-20)=i by omega];rfl

theorem single (x : Row) (d : Int) (u : Bool) (n : Nat) :
    series u (!u) (List.replicate n false) x d =
      intervene x (258*n+lag u) (d-82*↑n+port u) := by
  induction n generalizing x d with
  | zero => simpa [series] using oneChange x d u
  | succ n ih =>
    funext i
    rw [List.replicate_succ,series,genuine,ih,prepend,
      show d-82-82*↑n+port u=d-82*↑(n+1:Nat)+port u by omega,
      show 258+(258*n+lag u)=258*(n+1)+lag u by omega]

theorem raw (x : Row) (d : Int) (n : Nat) (u : Bool) :
    trial x d (List.replicate n false) u (!u)=changed x d n u := by
  funext i
  rw [trial,single,prepend,changed,Nat.add_assoc]

variable {x : Row} {d : Int}

theorem Seed.cause (h : Seed x d false) (n : Nat) (u : Bool) :
    FirstAt (Empty (changed x d n u) d) (11+3*n) ∧
    ∀k i : Nat,¬hit (changed x d n u i) (d-164-82*↑n-41*↑k) := by
  have a := h.empty u (List.replicate n false)
  have b := h.silent u (List.replicate n false)
  rw [raw,List.length_replicate] at a b
  exact ⟨a,b⟩

theorem Seed.live (h : Seed x d false) (n : Nat) :
    let j := d-164-82*↑n
    let t := 641+258*n
    run x t (j+26)=false ∧ run x (t+20) (j+19)=true ∧
    changed x d n true (t+20) (j+19)=false ∧
    First x j (t+96) ∧ ∀k,¬Empty (run x) d k := by
  have a := h.inlet.ordinary n
  rw [←run_add] at a
  have b := (a.firstTape false).1
  have c := a.secondTape false false
  rw [firstRow,Gate.ordinary] at b
  rw [lastRow,firstRow,Gate.ordinary,Gate.ordinary,←run_add] at c
  have r := h.arrival false (List.replicate n false) 0
  rw [original,List.length_replicate,Int.natCast_zero,Int.mul_zero,Int.sub_zero,
    Nat.mul_zero,Nat.add_zero,show 737+258*n=641+258*n+96 by omega] at r
  refine ⟨b,c,?_,r.1,fun k => ?_⟩
  · dsimp only
    rw [changed,lag,if_pos rfl,Nat.add_zero,port,if_pos rfl,
      intervene,if_neg (by omega),Nat.add_sub_cancel_left]
    have q := a.secondTape true false
    rw [lastRow,Gate.ordinary,firstRow] at q
    exact q
  have q := h.before false false (List.replicate n false) (k:=k) (.inr rfl)
  rwa [original] at q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair

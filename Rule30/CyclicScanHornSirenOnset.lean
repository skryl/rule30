import Rule30.CyclicScanHornSirenPops

/-! A marked read in the original program occurs first on the generated one. The bare adjacency criterion in the compiled tape becomes true at the next pop and stays true. The other branch has no marked read at any time. -/
namespace Rule30.CyclicScan.HornSiren
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Siren
open Pulse (Word)
set_option Elab.async false

open Key

def firstPop (p : Nat) := 4*date p

theorem primaryAt (p k : Nat) : key p (4*k)=primary p k := by
  rw [key,show 4*k/4=k by omega,show 4*k%4=0 by omega];rfl

theorem earliestKey (p : Nat) : key p (firstPop p)=badge := by
  rw [firstPop,primaryAt,primary,if_neg (by unfold date;omega),
    if_neg (by unfold date;omega),if_neg (by omega),Nat.sub_self]
  rfl

theorem noEarlier (p k : Nat) (h : k<firstPop p) : key p k≠badge := by
  unfold firstPop at h
  have v : k/4<date p := by omega
  rw [key,task,primary,doubledAt,decide_eq_false (by omega)]
  split
  · split
    · decide
    split
    · decide
    decide
  simp

def initialState (p : Nat) (b : Bool) := CTS.initial original.prog (input p b)

theorem emitted {p i : Nat} {b : Bool} (h : First original (initialState p b) i) :
    send (key p (4*i)) b=flag := by
  obtain ⟨u,_,f,r,_,_⟩ := Siren.generated original _ _ h
  obtain ⟨⟨v,g⟩,a⟩ := matchesAt p b (4*i)
  change orbit p b (4*i)=_ at f
  rw [f] at g
  have e : on (key p (4*i)) b=true :=
    (List.cons.inj (show true::false::false::false::render (plain u)=_
      from congrArg CTS.Config.tape g)).1.symm
  rw [←a,e]
  exact r

theorem startsBurst (p : Nat) :
    Burst (orbit p true (firstPop p+1)).tape := by
  obtain ⟨v,_,h⟩ := pop p true (firstPop p)
  rw [h,earliestKey]
  exact (by simpa using beacon v [])

theorem first (p : Nat) : First original (initialState p true) (date p) := by
  obtain ⟨i,l,h⟩ := (onset original (input p true) (firstPop p+1)).mp
    ((test _).mpr (startsBurst p))
  obtain ⟨j,r⟩ := (earliest original (input p true)).mp ⟨i,h⟩
  have e := (flagged _ _).mp (emitted (p:=p) (b:=true) r)
  have z : firstPop p≤4*j := Nat.le_of_not_lt (fun a => noEarlier p _ a e.1)
  have w : j≤i := Nat.le_of_not_lt (fun a => r.2 i a h)
  unfold firstPop at l z
  rwa [show date p=j by omega]

theorem reports (p : Nat) (b : Bool) :
    Halts CTS.next original.marked (initialState p b) ↔ b=true := by
  constructor
  · intro h
    obtain ⟨j,r⟩ := (earliest original (input p b)).mp h
    exact ((flagged _ _).mp (emitted (p:=p) (b:=b) r)).2
  rintro rfl
  exact ⟨date p,(first p).1⟩

theorem persistent (p : Nat) (b : Bool) (k : Nat) :
    Burst (orbit p b k).tape ↔ b=true ∧ firstPop p<k := by
  rw [←test,orbit]
  cases b
  · rw [onset]
    exact iff_of_false (fun ⟨i,_,h⟩ => Bool.false_ne_true
      ((reports p false).mp ⟨i,h⟩)) (by simp)
  rw [exactFirst original _ _ (first p)]
  simp [firstPop]

end Rule30.CyclicScan.HornSiren

import Rule30.CanalBallotLimit
import Rule30.WatchHeadCanalPollClock

/-!
Sharp witnesses for the exact Poll aperture, on the same two-sided
medium with no other carrier. In the longest history, eleven initial
differences reduce to the final pair of live pins.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot
open Ancestry Packet
open Poll (sea post laps)
open Repetition (vote)
open Meter.Thirteen (Released Active)
set_option Elab.async false

def delta (m : Vote) (s : Nat) := (value m s ^^^ value 0 s) <<< 1

def source (d : Int) (m : Vote) (s : Nat) : Row := fun j =>
  sea d (11-s) j ^^ (delta m s).testBit (j-d).toNat

def cell (m : Vote) (s i : Nat) :=
  ground (9-s) (83-i) ^^ (delta m s).testBit (i-1)

variable {x : Row} {d j : Int} {m : Vote} {a b c : Bool} {s t : Nat}

theorem rest (k : Nat) (d : Int) : source d 0 k=sea d (11-k) := by
  funext j;simp [source,delta]

private theorem outer : ∀ m : Vote,∀ t : Fin 6,t.val≤limit m →
    delta m t.val<2^42 ∧ (delta m t.val).testBit 0=false ∧
    (delta m t.val).testBit 1=false := by decide +kernel

theorem outside (l : s≤5) (g : s≤limit m) (u : j≤d ∨ d+42≤j) :
    source d m s j=sea d (11-s) j := by
  have b := outer m ⟨s,by omega⟩ g
  rw [source]
  rcases u with u|u
  · rw [show (j-d).toNat=0 by omega,b.2.1,Bool.xor_false]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.1
    (Nat.pow_le_pow_right (by decide) (show 42≤(j-d).toNat by omega))),Bool.xor_false]

theorem safe (d : Int) (l : s≤5) (g : s≤limit m) :
    Lower (source d m s) d (11-s) ∧ ¬hit (source d m s) d := by
  constructor
  · intro i;rw [outside l g (by omega),Poll.seaLower]
  have u := Poll.calm d (11-s) 0 0
  rw [run,Int.natCast_zero,Int.mul_zero,Int.sub_zero,hit] at u
  rw [hit,outside l g (by omega)]
  have e : source d m s (d+1)=sea d (11-s) (d+1) := by
    rw [source,show (d+1-d).toNat=1 by omega,(outer m ⟨s,by omega⟩ g).2.2,Bool.xor_false]
  rw [e];exact u

private theorem point (d : Int) (m : Vote) (l : s≤5) {i : Nat} (e : i≤44) :
    source d m s (d-1+↑i)=cell m s i := by
  rw [source,cell,show (d-1+↑i-d).toNat=i-1 by omega]
  have w : Lower (sea d (11-s)) (d+82) (9-s) := by
    have u := Poll.intact d (11-s) 1
    have p : ∀ i,ground (11-s) (i+41*11)=ground (9-s) i := by
      intro i
      have r (n : Nat) : ground (11-s) (i+41*n)=ground (11-s+n) i := by
        induction n generalizing i with
        | zero => simp
        | succ n ih =>
          rw [show i+41*(n+1)=i+41+41*n by omega,ih,ground,skew]
          rfl
      rw [r,ground,ground,field,field,show (11-s+11)%13=(9-s)%13 by omega]
    intro i
    have r := u (i+41*11)
    rw [p,show d+533*↑(1:Nat)-↑(i+41*11:Nat)=d+82-↑i by omega] at r
    exact r
  rw [show d-1+↑i=d+82-↑(83-i:Nat) by omega,w]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
private theorem checks : ∀ m : Vote,∀ s : Fin 5,s.val+1≤limit m → ∀ i : Fin 43,
    localRule (cell m (s.val+1) i.val) (cell m (s.val+1) (i.val+1))
      (cell m (s.val+1) (i.val+2))=cell m s.val (i.val+1) := by
  decide +kernel

theorem advance (d : Int) (l : s+1≤5) (g : s+1≤limit m) :
    Rule30.step (source d m (s+1))=source d m s := by
  have z : Rule30.step (sea d (11-(s+1)))=sea d (11-s) := by
    have p := Poll.cycle d (11-(s+1)) 1
    rw [show 11-(s+1)+1=11-s by omega] at p
    exact p
  funext j
  by_cases u : j<d ∨ d+42<j
  · rw [outside (by omega) (by omega) (by omega),←z,Rule30.step,Rule30.step,
      outside l g (by omega),outside l g (by omega),outside l g (by omega)]
  let i : Fin 43 := ⟨(j-d).toNat,by omega⟩
  have a := checks m ⟨s,by omega⟩ g i
  dsimp only at a
  rw [←point d m l (by omega),←point d m l (by omega),←point d m l (by omega),
    ←point d m (by omega) (by omega)] at a
  have v : d-1+↑(i.val+1:Nat)=j := by unfold i;dsimp;omega
  rw [v,show d-1+↑i.val=j-1 by omega,show d-1+↑(i.val+2:Nat)=j+1 by omega] at a
  exact a

theorem start (d : Int) (a b c : Bool) : source d (index a b c) 0=Poll.row d a b c := by
  have tab : ∀ a b c : Bool,∀ i : Fin 42,
      (delta (index a b c) 0).testBit i.val=
        if i.val=24 then a else if i.val=30 then b else if i.val=41 then c else false :=
    by decide +kernel
  funext j
  by_cases v : j≤d ∨ d+42≤j
  · rw [outside (by decide) (Nat.zero_le _) v,Poll.row,Poll.change,if_neg (by omega),
      if_neg (by omega),if_neg (by omega),Bool.xor_false]
  rw [source,Poll.row,Poll.change]
  have g := tab a b c ⟨(j-d).toNat,by omega⟩
  simp only [show (j-d).toNat=24 ↔ j=d+24 by omega,
    show (j-d).toNat=30 ↔ j=d+30 by omega,show (j-d).toNat=41 ↔ j=d+41 by omega] at g
  rw [g]

theorem reached (d : Int) (l : s≤5) (g : s≤limit m) (t : Nat) (u : t≤s) :
    run (source d m s) t=source d m (s-t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih (by omega),show s-t=s-(t+1)+1 by omega,advance d (by omega) (by omega)]

theorem history (d : Int) (a b c : Bool) (l : s≤5) (g : s≤limit (index a b c)) :
    let x := source d (index a b c) s
    Lower x d (11-s) ∧ Quiet x d s ∧ run x s=Poll.row d a b c := by
  refine ⟨(safe d l g).1,?_,?_⟩
  · intro t u
    rw [reached d l g t (by omega)]
    exact (safe d (by omega : s-t≤5) (by omega : s-t≤limit (index a b c))).2
  dsimp only
  rw [reached d l g s (Nat.le_refl _),Nat.sub_self,start]

theorem delivery (d : Int) (v : vote a b c=true) (n : Nat) (l : s≤5)
    (g : s≤limit (index a b c)) :
    First (source d (index a b c) s) (d-41*↑n) (s+(156+129*n)) := by
  obtain ⟨w,q,y⟩ := history d a b c l g
  have z := (Poll.ready d a b c).arrive v n
  constructor
  · rw [run_add,y];exact z.1
  intro j e
  by_cases f : j<s
  · cases n with
    | zero => rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero];exact q j f
    | succ n => exact (Ancestry.wall w (show Quiet _ _ j from fun t h => q t (by omega))).far n
  rw [show j=s+(j-s) by omega,run_add,y]
  exact z.2 (j-s) (by omega)

theorem sharp (d : Int) :
    let x := source d 6 5
    Lower x d 6 ∧ Quiet x d 5 ∧ Poll.Input (run x 5) d false true true ∧
    First x d 161 ∧ First x (d-41) 290 := by
  have u := history d false true true (s:=5) (by decide) (by decide)
  have v := delivery (a:=false) (b:=true) (c:=true) d (by decide) 0
    (s:=5) (by decide) (by decide)
  rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero] at v
  refine ⟨u.1,u.2.1,?_,v,?_⟩
  · exact fun i _ => congrFun u.2.2 i
  exact delivery (a:=false) (b:=true) (c:=true) d (by decide) 1 (s:=5) (by decide) (by decide)

theorem queue (n : Nat) (a b c : Bool) (l : s≤5) (g : s≤limit (index a b c)) :
    let x := run (source (post n) (index a b c) s) s
    if vote a b c then Released x (laps n) else Active x := by
  dsimp only
  rw [(history _ _ _ _ l g).2.2]
  split
  · rename_i e;exact (Poll.ready _ _ _ _).release e
  rename_i e;exact Poll.running _ (by simpa using e)

theorem pair (d : Int) (b c : Bool) (j : Int) :
    source d (index false b c) 1 j=
      (sea d 10 j ^^ (if j=d+29 then b else if j=d+40 then c else false)) := by
  have tab : ∀ b c : Bool,∀ i : Fin 42,
      (delta (index false b c) 1).testBit i.val=
        if i.val=29 then b else if i.val=40 then c else false := by decide +kernel
  by_cases v : j≤d ∨ d+42≤j
  · rw [outside (by decide) (by cases b <;> cases c <;> decide) v,if_neg (by omega),
      if_neg (by omega),Bool.xor_false]
  have g := tab b c ⟨(j-d).toNat,by omega⟩
  simp only [show (j-d).toNat=29 ↔ j=d+29 by omega,
    show (j-d).toNat=40 ↔ j=d+40 by omega] at g
  rw [source,g]

theorem oneTick (d : Int) :
    let x := source d 6 1
    let y := source d 2 1
    (∀ i,x i≠y i ↔ i=d+40) ∧
    run x 1=Poll.row d false true true ∧ run y 1=Poll.row d false true false ∧
    First x d 157 ∧ ∀ t,¬hit (run y t) d := by
  have u := history d false true true (s:=1) (by decide) (by decide)
  have v := history d false true false (s:=1) (by decide) (by decide)
  have h := delivery (a:=false) (b:=true) (c:=true) d (by decide) 0
    (s:=1) (by decide) (by decide)
  rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero] at h
  refine ⟨?_,u.2.2,v.2.2,h,?_⟩
  · intro i
    change source d (index false true true) 1 i≠source d (index false true false) 1 i ↔ _
    rw [pair,pair]
    by_cases z : i=d+40
    · subst i;simp
    simp [z]
  intro t
  cases t with
  | zero => exact v.2.1 0 (by decide)
  | succ t =>
    change ¬hit (run (source d (index false true false) 1) (t+1)) d
    rw [Nat.add_comm,run_add,v.2.2]
    have f := Poll.quiet (a:=false) (b:=true) (c:=false) d (by decide) 0 t
    rwa [Int.natCast_zero,Int.mul_zero,Int.sub_zero] at f

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot

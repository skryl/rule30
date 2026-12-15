import Rule30.CompassBellCrestTempoFieldDuoClock

/-! Two interpretations of the physical header. A three-bit header
selects a productive single-phase appendant 101. With a zero-length
header, launches are pure deletions. In particular, when the first
head is zero, both interpretations reach the second live command
on ordinary tick six. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
open Fast (Clock shape)
open Pulse (Word)
open CTS (Program Config next initial)
open Focus.Path (state live elapsed)

def program (grow : Bool) : Program where
  size := 1
  positive := by decide
  rules _ := if grow then [true,false,true] else []

def target (grow : Bool) : Plan.Target where
  prog := program grow
  mark := ⟨0,by exact Nat.zero_lt_one⟩
  width := 3
  expands := by decide
  fits _ := by cases grow <;> simp [program]

variable (grow a b : Bool) (n : Nat)

def second := cost (program grow) 0 a (b::List.replicate n false)

theorem loaded : (clock a b n).Loaded (program grow) := by
  cases grow
  · rfl
  change List.ofFn (fun i : Fin 3 =>
    Ruler.frame (board a b n) 1 (edge+1+↑i.val))=[true,false,true]
  have e : ∀i : Fin 3, Ruler.frame (board a b n) 1 (edge+1+↑i.val)=decide (i.val≠1) := by
    intro i
    rw [phaseOne _ _ _ _ (by omega),decide_eq_true (by unfold stopAt;omega),Bool.xor_true]
    apply Bool.eq_iff_iff.mpr
    simp only [show ∀p:Bool,(!p)=true ↔ p=false by decide,rail,stopAt,decide_eq_false_iff_not,decide_eq_true_eq]
    omega
  rw [funext e]
  rfl

theorem stepAt (i : Nat) (h : live (program grow) (tape a b n) (i+1)) :
    let c := clock a b n
    let u := elapsed (program grow) (tape a b n) i
    let s := state (program grow) (tape a b n) i
    c.State s u ∧ c.parse (c.row u) (3*i) s.tape=true ∧
    ∃ t,0<t ∧ (∀d,c.RawMove (shape (program grow)) (c.row u) d ↔ d=t) ∧
      u+t=elapsed (program grow) (tape a b n) (i+1) ∧ c.State (next s) (u+t) :=
  Focus.Path.move (loaded grow a b n) rfl h

theorem contacts :
    let c := clock a b n
    let x := board a b n
    let u := second grow a b n
    let w := b::List.replicate n false
    c.parse x 0 (tape a b n)=true ∧
    (∀d,c.RawMove (shape (program grow)) x d ↔ d=u) ∧
    c.parse (c.row u) 3 (w++production (program grow) 0 a)=true ∧
    c.tap 1=high ∧ c.tap 4=low ∧ x high=a ∧ c.row u low=b := by
  let c := clock a b n
  let w := b::List.replicate n false
  let u := second grow a b n
  have l : c.E+0=launch 0 (a::w) := rfl
  have r : c.E+u=launch 3 (w++production (program grow) 0 a) :=
    (crossed (program grow) 0 a w).2
  have p := (c.parsed l 0 (a::w)).mpr ⟨rfl,rfl⟩
  have q := c.rawMove (loaded grow a b n) l
  rw [c.zero] at p q
  obtain ⟨h,g⟩ := taps a b n
  obtain ⟨j,_,f⟩ := rays a b n
  refine ⟨p,q,(c.parsed r ..).mpr ⟨rfl,rfl⟩,h,g,j,?_⟩
  have s : 2^5 ∣ 2^(limit 3 w)*Queue.body (production (program grow) 0 a) := by
    apply Nat.dvd_mul_right_of_dvd
    apply Nat.pow_dvd_pow
    unfold limit w
    rw [List.length_cons]
    omega
  obtain ⟨k,z⟩ := s
  change c.row (skip 0 a+2^(limit 3 w)*Queue.body (production (program grow) 0 a)) low=b
  rw [z,c.periodic _ 5 _ _ (by rw [←g];exact c.decrease 4)]
  change run (board a b n) (2*skip 0 a) (low+↑(2*skip 0 a:Nat))=b
  rw [show 2*skip 0 a=delay a by cases a <;> decide]
  exact f

theorem secondDate (u : grow=false ∨ a=false) :
    2*second grow a b n=delay a := by
  have z : production (program grow) 0 a=[] := by
    rcases u with rfl|rfl
    · cases a <;> rfl
    rfl
  rw [second,cost,z,Queue.body,Nat.mul_zero,Nat.add_zero]
  cases a <;> decide

theorem zeros (d : Nat) : ¬(target grow).marked
    (iterateSource next (initial (program grow) (List.replicate n false)) d) := by
  induction d generalizing n with
  | zero =>
    intro h
    cases n <;> cases h.2
  | succ d ih =>
    rw [iterateSource]
    cases n with
    | zero => exact ih 0
    | succ n =>
      rw [List.replicate_succ,show next (initial (program grow) (false::List.replicate n false))=
          initial (program grow) (List.replicate n false) by
        simp [next,initial,program]]
      exact ih n

theorem reaches : Halts next (target grow).marked (initial (program grow) (tape a b n)) ↔
    (a||b)=true := by
  constructor
  · intro g
    cases a <;> cases b
    · exact False.elim (zeros grow (n+2) g.choose (by
        rw [List.replicate_succ,List.replicate_succ]
        exact g.choose_spec))
    all_goals rfl
  intro g
  cases a
  · cases b
    · contradiction
    exact ⟨1,by simp [iterateSource,tape,next,initial,target,program],by simp [iterateSource,tape,next,initial,program]⟩
  exact ⟨0,rfl,rfl⟩

theorem alarm (i : Nat) :
    Column.Heartbeat.breaks (code.row (tape a b n)) i ↔
      Halts next (target grow).marked (initial (program grow) (tape a b n)) ∧ i=33754 := by
  rw [reaches,tape,encoded,List.length_replicate,(prepared ..).heartbeat]

theorem observer :
    (∃i,Column.Heartbeat.lost (board a b n) i) ↔
      ∃m,(clock a b n).RawReport (shape (program grow)) 0 m 0 := by
  exact (prepared a b n).ordinary.event.trans ((reaches grow a b n).symm.trans
    ((clock a b n).rawObserver (p:=target grow) (loaded grow a b n) rfl))

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo

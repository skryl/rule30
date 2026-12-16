import Rule30.TideRegisterRetry
import Rule30.TideRegisterGate

/-! A lossy link. After tick 374 any traffic at or beyond site
42 is permitted. Each phase-11 packet is either erased completely,
an idle word or a request. The interface explicitly describes
the external writes, leaving the sender problem open. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register.Retry
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}
open Rule30.TideKernel.Watch (tone mode tick wide decode lowWide admitWide nextWide sameWide
  readWide writeWide quietHigh retrieve erase readback)
open Center.Reverse renaming word → wrd
open Rule30.TideKernel.Watch.RepeatPort (symbol)
open DoubleRelay.Bobbin.Track
variable {z : Row}

abbrev Wire := Nat → Option Bool
abbrev Movie := Nat → Row

variable {s : Wire} {m : Movie}

def visit (n : Nat) := 385+22*n

def inputAt (s : Wire) (t : Nat) :=
  if 374<t ∧ t%22=11 then s ((t-385)/22) else none

theorem event (s : Wire) (n : Nat) : inputAt s (visit n)=s n := by
  unfold inputAt visit
  rw [if_pos (by omega),show (385+22*n-385)/22=n by omega]

theorem schedule (e : inputAt s t=some b) :
    374<t ∧ t%22=11 ∧ visit ((t-385)/22)=t ∧ s ((t-385)/22)=some b := by
  unfold inputAt at e
  split at e
  · exact ⟨by omega,by omega,by unfold visit;omega,e⟩
  contradiction

def patch (x : Row) : Option Bool → Row
  | none => x
  | some b => fun i =>
      if 33≤i ∧ i<41 then (symbol b).testBit (i-33).toNat else x i

structure Link (s : Wire) (m : Movie) : Prop where
  start : ∀t,t≤374 → m t=run (row true) t
  next : ∀t,374≤t → ∀i : Int,i<42 →
    m (t+1) i=patch (Rule30.step (m t)) (inputAt s (t+1)) i

def play (s : Wire) : Movie
  | 0 => row true
  | t+1 => patch (Rule30.step (play s t)) (inputAt s (t+1))

theorem replay (s : Wire) : Link s (play s) := by
  constructor
  · intro t l
    induction t with
    | zero => rfl
    | succ t ih => rw [play,inputAt,if_neg (by omega),patch,ih (by omega),run]
  intro t l i _
  rw [play]

theorem retain (h : Guard x u y) (a : ∀i : Int,i<19 → z i=y i) :
    Guard x u z := by
  have f (n : Nat) (i : Int) (b : i+↑n<19) : run z n i=run y n i := by
    apply light_cone
    intro j w g
    exact a _ (by omega)
  have restart (k : Nat) (e : (u+k)%11=0) (q : k≤11) : Pool (run z k) := by
    have p := h.poolAt k e
    constructor
    · intro j v;rw [f _ _ (by omega),p.1 j v]
    rw [←p.2]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases b : j<8
    · rw [Center.word_bit _ _ b,Center.word_bit _ _ b,f _ _ (by omega)]
    have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt b)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) d)]
  let k := 11-u%11
  have r : (u+k)%11=0 := by unfold k;omega
  have p := restart k r (by unfold k;omega)
  constructor
  · intro n i e
    by_cases w : n≤k
    · rw [f _ _ (by unfold k at *;omega),h.quiet _ _ e]
    have d := reset (pool x) (u+k) r
    have g : run z n=run (run z k) (n-k) := by
      rw [←run_add,Nat.add_sub_of_le (by omega)]
    rw [g]
    rcases e with v|⟨rfl,v⟩
    · rw [protectedSites p d _ _ v,←run_add,show u+k+(n-k)=u+n by omega]
    rw [absent p (by unfold Opens at *;omega),absent (pool x) v]
  intro n e
  by_cases w : n≤k
  · exact restart n e (by unfold k at *;omega)
  have g := reset p (n-k) (by omega)
  rwa [←run_add,Nat.add_sub_of_le (by omega)] at g

theorem Link.west (h : Link s m) (l : 374≤t) :
    Guard (fun i => (seed true).testBit (i.toNat+2)) t (m t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases a : t+1=374
    · rw [a,h.start _ (by decide)]
      exact (guard _).advance 374
    have d := ih (by omega)
    apply retain (d.advance 1)
    intro i b
    rw [h.next t (by omega) _ (by omega)]
    cases inputAt s (t+1) with
    | none => rfl
    | some c =>
      rw [patch];dsimp only;rw [if_neg (by omega)]
      rfl

theorem Link.drive (h : Link s m) (l : 374≤t) :
    (m t 5).toNat=Rule30.TideKernel.Cursor.drive t := by
  have g := (h.west l).quiet 0 5 (.inl (by decide))
  change m t 5=run (row true) t 5 at g
  have v : ∀r : Fin 11,((Tidepool.low r.val).testBit 5).toNat=
      (if r.val=0 ∨ r.val=9 then 0 else 1) := by decide
  rw [g,neighborhood (Watch.known true)]
  exact v ⟨t%11,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch.Register.Retry

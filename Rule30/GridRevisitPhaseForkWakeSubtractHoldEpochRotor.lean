import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochSwitchLoad

/-!
A staggered register on 18 moving rays. Every 272 ticks the command
toggles and its old value selects hold or decrement on a two-bit word.
At exhaustion the same early taps return the unchanged word instead.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor
open LampStop.Octave.Half.Band
open HiddenFollow.Phase (eff)
open HiddenTile (Strip tick)
open Ruler (frame)
open Switch (drive)
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

structure Reg where
  z : Bool
  q : Bool
  g : Bool
  deriving DecidableEq, Repr

def Reg.seed (r : Reg) := 0x29f00+r.z.toNat+2*r.q.toNat+16*r.g.toNat
def Reg.next (r : Reg) : Reg := ⟨r.z ^^ (r.g && !r.q), r.q ^^ r.g, !r.g⟩
def Reg.value (r : Reg) := 4*r.z.toNat+2*r.q.toNat+(!r.g).toNat
def Reg.during (r : Reg) (s : Bool) := if s then r.next else r
def Reg.roll (r : Reg) (m : Nat) : Reg := Nat.rec r (fun _ a => a.next) m
def Reg.layer (r : Reg) (s c : Bool) := Layer (drive s c) 18 r.seed

theorem Reg.arith (r : Reg) : r.next.value=(r.value+7)%8 ∧ r.value<8 := by
  rcases r with ⟨_|_,_|_,_|_⟩ <;> decide

theorem Reg.count (r : Reg) (m : Nat) : (r.roll m).value=(r.value+7*m)%8 := by
  induction m with
  | zero => exact (Nat.mod_eq_of_lt r.arith.2).symm
  | succ m ih =>
    change (r.roll m).next.value=_
    rw [(r.roll m).arith.1,ih]
    omega

theorem Reg.pins (r : Reg) : r.seed.testBit 0=r.z ∧ r.seed.testBit 1=r.q ∧
    r.seed.testBit 4=r.g := by
  rcases r with ⟨_|_,_|_,_|_⟩ <;> decide

theorem Reg.early (r : Reg) (s c : Bool) :
    (r.layer s c 16).testBit 1=(r.during s).q ∧
    (r.layer s c 17).testBit 0=(r.during s).z := by
  rcases r with ⟨_|_,_|_,_|_⟩ <;> cases s <;> cases c <;> decide +kernel

theorem Reg.cycle (r : Reg) : r.layer true false 272=r.next.seed := by
  rcases r with ⟨_|_,_|_,_|_⟩ <;> decide +kernel

theorem pressure {n w : Nat} (p : w<2^n) (q : Fin 4) :
    tick (2^n*q.val+w)%2^n=tick (2^n*eff q.val+w)%2^n := by
  have b := (by decide : ∀q : Fin 4,
    q.val.testBit 0=(eff q.val).testBit 0 ∧
    (q.val.testBit 0 || q.val.testBit 1)=
      ((eff q.val).testBit 0 || (eff q.val).testBit 1)) q
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases a : i<n
  · simp only [Nat.testBit_mod_two_pow,Nat.testBit_xor,tick,Nat.testBit_or,
      Nat.testBit_shiftRight,Nat.testBit_two_pow_mul_add _ p,if_pos a]
    by_cases h : 2+i<n
    · rw [if_pos h,if_pos h,if_pos (show 1+i<n by omega),if_pos (show 1+i<n by omega)]
    by_cases d : 1+i<n
    · rw [if_pos d,if_pos d,if_neg h,if_neg h,show 2+i-n=0 by omega,b.1]
    rw [if_neg d,if_neg d,if_neg h,if_neg h,show 1+i-n=0 by omega,show 2+i-n=1 by omega,b.2]
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_false a]
  rfl

variable {x y : Row} {j : Int} {k t n w : Nat} {c : Bool} {r : Reg} {u : Clock}

theorem fly (h : Strip x (j-↑n) n w) (a : w<2^n)
    (g : Idle u x j t) : Strip (frame x t) (j-↑n) n (Layer u n w t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    have l : Layer u n w t<2^n := by
      cases t with
      | zero => exact a
      | succ t => rw [Layer];exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    obtain ⟨q,v,e⟩ := (g t (by omega)).small
    have b := pressure l q
    rw [e] at b
    exact (HiddenTile.Pace.join (ih (fun i d => g i (by omega))) v l).next.trim (by omega) b

def Port (x : Row) (j : Int) (k : Nat) (c : Bool) :=
  Idle (drive true false) x j (272*k) ∧
  Strip (frame x (272*k)) j (Table.size false c c) (Table.detail false c c)

def Live (x : Row) (j : Int) (k : Nat) (c : Bool) (r : Reg) :=
  Port x j k c ∧ Strip x (j-18) 18 r.seed

theorem Port.congr (h : Port x j k c) (e : ∀i,j≤i → y i=x i) : Port y j k c := by
  constructor
  · intro t l
    obtain ⟨q,z,w⟩ := h.1 t l
    refine ⟨q,?_,w⟩
    intro i b
    rw [Ruler.same e _ _ (by omega)]
    exact z i b
  intro i b
  rw [Ruler.same e _ _ (by omega)]
  exact h.2 i b

theorem Port.succ (h : Port x j (k+1) c) : Port (frame x 272) j k c := by
  constructor
  · intro i a
    obtain ⟨q,z,w⟩ := h.1 (272+i) (by omega)
    rw [Ruler.add] at z
    refine ⟨q,z,?_⟩
    rw [w,drive,drive,if_pos rfl,if_pos rfl,Table.clock,Table.clock,
      show (25+(272+i))%68=(25+i)%68 by omega]
  rw [←Ruler.add,show 272+272*k=272*(k+1) by omega]
  exact h.2

theorem Port.start (h : Port x j k c) :
    Idle (drive (decide (0<k)) c) x j 17 := by
  intro t l
  by_cases e : 0<k
  · rw [decide_eq_true e]
    exact h.1 t (by omega)
  have a : k=0 := by omega
  subst k
  have b := h.2
  rw [Nat.mul_zero,Ruler.origin] at b
  have v : Strip x j (First.pad.width+Table.size false c c) (First.pad.advance c 0) := by
    simpa only [First.pad,Pad.advance,Nat.zero_add,Nat.pow_zero,Nat.one_mul,Nat.add_zero] using b
  refine ⟨First.pad.advance c t,?_,rfl⟩
  intro i w
  have z : 36≤Table.size false c c := by cases c <;> decide
  exact First.pad.known v t i (by omega)

theorem Reg.bound (a : Reg) : a.seed<2^18 := by
  rcases a with ⟨_|_,_|_,_|_⟩ <;> decide

theorem Live.read (h : Live x j k c r) :
    x (j-18)=r.z ∧ x (j-17)=r.q ∧ x (j-14)=r.g := by
  have a := h.2 0 (by decide)
  have b := h.2 1 (by decide)
  have d := h.2 4 (by decide)
  rw [show j-18+↑(0:Nat)=j-18 by omega] at a
  rw [show j-18+↑(1:Nat)=j-17 by omega] at b
  rw [show j-18+↑(4:Nat)=j-14 by omega] at d
  exact ⟨a.trans r.pins.1,b.trans r.pins.2.1,d.trans r.pins.2.2⟩

theorem Live.report (h : Live x j k c r) :
    frame x 16 (j-17)=(r.during (decide (0<k))).q ∧
    frame x 17 (j-18)=(r.during (decide (0<k))).z := by
  have v (n : Nat) (l : n≤17) : Strip (frame x n) (j-18) 18 (r.layer (decide (0<k)) c n) :=
    fly h.2 r.bound (fun i b => h.1.start i (by omega))
  have a := v 16 (by decide) 1 (by decide)
  have b := v 17 (by decide) 0 (by decide)
  rw [show j-18+↑(1:Nat)=j-17 by omega] at a
  rw [show j-18+↑(0:Nat)=j-18 by omega] at b
  exact ⟨a.trans (r.early _ _).1,b.trans (r.early _ _).2⟩

theorem Live.step (h : Live x j (k+1) c r) :
    Live (frame x 272) j k c r.next := by
  refine ⟨h.1.succ,?_⟩
  rw [←r.cycle]
  exact fly h.2 r.bound (fun i b => h.1.1 i (by omega))

theorem Live.repeat (h : Live x j k c r) (m : Nat) (l : m≤k) :
    Live (frame x (272*m)) j (k-m) c (r.roll m) := by
  induction m with
  | zero => rw [Nat.mul_zero,Nat.sub_zero,Ruler.origin];exact h
  | succ m ih =>
    have g := ih (by omega)
    rw [show k-m=k-(m+1)+1 by omega] at g
    rw [show 272*(m+1)=272*m+272 by omega,Ruler.add]
    exact g.step

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor

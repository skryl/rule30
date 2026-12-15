import Rule30.QuickStopBeatClock

/-! Two physical deliveries on oscillator returns. The second
can be tested with all eight assignments, both with the first
delivery intact and with only that one cell inverted. -/
namespace Rule30.Quick.Stop.Free.Port.Beat
open Rotor.Front.Pair.Compass.Queue.Flare
open Chime (after restart)
open Mode

def plain (w : Bool) : Fin 8 := if w then 0 else 1
def one (w : Bool) := if w then 2^92 else 0
def change (w : Bool) (q : Fin 8) :=
  let z := q.val ^^^ (plain w).val
  (if z.testBit 0 then 2^223 else 0) ||| (if z.testBit 1 then 2^219 else 0) |||
    (if z.testBit 2 then 2^218 else 0)

def delivered (w : Bool) := restart (start active) 22 (one w) 22
def incoming (w : Bool) := run (delivered w) 132
def terminal (w : Bool) (q : Fin 8) := restart (delivered w) 132 (change w q) 132

def history (w : Bool) (q : Fin 8) (t : Nat) :=
  if t<22 then run (start active) t else if t<154 then run (delivered w) (t-22)
  else run (terminal w q) (t-154)
def seed (w : Bool) := after (load active) 22 (one w) 22
def cap (w : Bool) (q : Fin 8) := after (seed w) 132 (change w q) 132

variable (w : Bool) (q : Fin 8)

theorem firstAt : delivered w=Chime.modify (run (start active) 22) (one w) := by
  rw [delivered,Chime.offset _ (by decide),Nat.sub_self,run]

theorem lastAt : terminal w q=Chime.modify (incoming w) (change w q) := by
  rw [terminal,Chime.offset _ (by decide),Nat.sub_self,run];rfl

theorem noFirst : delivered false=run (start active) 22 := by
  rw [firstAt,show one false=0 from rfl,Chime.noEdit]

theorem noLast : terminal w (plain w)=incoming w := by
  rw [lastAt,show change w (plain w)=0 by cases w <;> decide,Chime.noEdit]

theorem missed : delivered true=Copy.flip (run (start active) 22) 93 := by
  rw [firstAt,show one true=2^92 from rfl,Chime.change];rfl

theorem restored : terminal true 1=Copy.flip (incoming true) 224 := by
  rw [lastAt,show change true 1=2^223 by decide,Chime.change];rfl

theorem early (t : Nat) (l : t<22) :
    history w q t=run (start active) t := if_pos l

theorem during (t : Nat) (h : 22≤t) (l : t<154) :
    history w q t=run (delivered w) (t-22) := by
  rw [history,if_neg (by omega),if_pos l]

theorem future (u : Nat) :
    history w q (154+u)=run (terminal w q) u := by
  rw [history,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem ordinary (t : Nat) : history false 1 t=run (start active) t := by
  have v : terminal false 1=incoming false := noLast false
  rw [history,v,incoming,noFirst,←run_add,←run_add,←run_add]
  split
  · rfl
  split
  · rw [Nat.add_sub_of_le (by omega)]
  rw [show 22+(132+(t-154))=t by omega]

theorem held : Primed (delivered w) ∧ (∀ n,Upper (delivered w) n (seed w)) ∧
    ∀ j<2,issued (start active) j=false := by
  have h := (ready active).path (w:=27) (k:=2) (east _ _) (by decide) (by decide +kernel)
  have g (n : Nat) := Chime.transfer (ready active) (n:=n) (east _ _) h.2.2 (d:=22)
      (mask:=one w) (by decide) (by cases w <;> decide)
  exact ⟨(g 0).1,fun n => (g n).2.1,h.2.2⟩

set_option maxRecDepth 5500
set_option maxHeartbeats 5500000

theorem twelve : ∀ j<12,issued (delivered w) j=false :=
  ((held w).1.path (w:=27) ((held w).2.1 _) (by decide)
    (by cases w <;> decide +kernel)).2.2

theorem received :
    incoming w 224=(!w) ∧ incoming w 220=false ∧ incoming w 219=false := by
  have u := Chime.lookBack (held w).1 (n:=224) (t:=132) ((held w).2.1 _)
      (twelve w) (by decide)
  have a : incoming w 224=(Port.Queue.driveFrom (seed w) 0 132).testBit 223 := u 223 (by decide)
  have b : incoming w 220=(Port.Queue.driveFrom (seed w) 0 132).testBit 219 := u 219 (by decide)
  have c : incoming w 219=(Port.Queue.driveFrom (seed w) 0 132).testBit 218 := u 218 (by decide)
  rw [a,b,c]
  cases w <;> decide +kernel

theorem values :
    terminal w q 224=q.val.testBit 0 ∧
    terminal w q 220=q.val.testBit 1 ∧ terminal w q 219=q.val.testBit 2 := by
  rw [lastAt,Chime.modify,Chime.modify,Chime.modify,if_neg (by decide),if_neg (by decide),if_neg (by decide),
    (received w).1,(received w).2.1,(received w).2.2]
  revert w q
  decide +kernel

theorem outside (i : Int) (u : i≠224) (v : i≠220) (r : i≠219) :
    terminal w q i=incoming w i := by
  rw [lastAt,Chime.modify]
  split
  · rfl
  unfold change
  dsimp only
  rw [Nat.testBit_or,Nat.testBit_or]
  have a : (223:Nat)≠(i-1).toNat := by omega
  have b : (219:Nat)≠(i-1).toNat := by omega
  have c : (218:Nat)≠(i-1).toNat := by omega
  split <;> split <;> split <;>
    simp only [Nat.testBit_two_pow,decide_eq_false a,decide_eq_false b,decide_eq_false c,
      Nat.zero_testBit,Bool.or_false,Bool.xor_false]

theorem arrived :
    Primed (terminal w q) ∧ (∀ n,Upper (terminal w q) n (cap w q)) ∧
    ∀ t<154,history w q t 3=idle t := by
  have e : change w q % 2^(20+11*12-132)=0 := by revert w q;decide +kernel
  have g (n : Nat) := Chime.transfer (held w).1 (n:=n) ((held w).2.1 _)
      (twelve w) (d:=132) (mask:=change w q) (by decide) e
  refine ⟨(g 0).1,fun n => (g n).2.1,?_⟩
  intro t l
  by_cases v : t<22
  · rw [early _ _ _ v]
    exact (ready active).running (held w).2.2 v
  rw [during _ _ _ (by omega) l,(held w).1.running (twelve w) (by omega),
      idle,idle,show (t-22)%11=t%11 by omega]

end Rule30.Quick.Stop.Free.Port.Beat

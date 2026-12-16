import Rule30.QueueDialDockFilm
import Rule30.WatchHeadCanalFit

/-! Fit a single stationary receiver west of the entire Dual strip.
The original 75-cell initialization and every future moving row
east of the cut are preserved. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock
open Vote (Bits)
open Tower.Sentry.Canal
open Ruler (frame)

def timer (v : Bits) := 112*(491025-(131200*v.a.toNat+16368*v.b.toNat+510*(!v.c).toNat))
def count (v : Bits) := timer v+11
def d (v : Bits) : Int := 41*↑(count v)
def shift (v : Bits) := d v+25-↑(timer v)
def source (v : Bits) : Row := fun i => Solo.row v (i-shift v)
def strip := 0x1be372a
def prepared (v : Bits) := lay (d v) 2 strip
def initial (v : Bits) := Latch.fit (source v) (timer v) (d v+25) (prepared v)
def view (v : Bits) (x : Row) : Row := fun i => x (shift v+i)
def code (v : Bits) := (contact v <<< 25) ||| strip
def stage (v : Bits) := lay (d v) 2 (code v)

variable (v : Bits)

theorem timing : timer v=Solo.date v := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem seed : Fast.Top (initial v) (shift v+1) (Solo.code v) := by
  intro i
  have a := (Latch.fitted (source v) (timer v) (d v+25) (prepared v)).2 0
    (by omega) (shift v+1+↑i) (by unfold shift;omega)
  change initial v _=source v _ at a
  rw [a,source,show shift v+1+↑i-shift v=1+↑i by omega,Solo.installed]

theorem preserved (t : Nat) (i : Int) (h : 1≤i) :
    view v (frame (initial v) t) i=frame (Solo.row v) t i := by
  obtain ⟨j,rfl⟩ : ∃j:Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [view,←Int.add_assoc,(seed v).run,(Solo.installed v).run]

theorem same (t : Nat) :
    Dual.strobe (view v (frame (initial v) t))=Dual.strobe (frame (Solo.row v) t) ∧
    Dual.alarm (view v (frame (initial v) t))=Dual.alarm (frame (Solo.row v) t) := by
  have h := Dual.untouched (x:=view v (frame (initial v) t)) (y:=frame (Solo.row v) t)
    (fun i l _ _ _ _ => preserved v t i l)
  have p : Dual.strobe (view v (frame (initial v) t))=Dual.strobe (frame (Solo.row v) t) := by
    rw [Dual.strobe,Dual.strobe,h.1,h.2,preserved _ _ _ (by decide)]
  exact ⟨p,by rw [Dual.alarm,Dual.alarm,p,Dual.result,Dual.result,
    preserved _ _ _ (by decide),preserved _ _ _ (by decide),preserved _ _ _ (by decide),
    preserved _ _ _ (by decide)]⟩

private theorem pack (f : Nat → Bool) (i : Nat) (l : i<4) :
    (Solo.pack f).testBit i=f i := by
  have h : ∀a b c d:Bool,∀k:Fin 4,
      (a.toNat+2*b.toNat+4*c.toNat+8*d.toNat).testBit k.val=
      (if k.val=0 then a else if k.val=1 then b else if k.val=2 then c else d) := by decide
  rw [Solo.pack,h (f 0) (f 1) (f 2) (f 3) ⟨i,l⟩]
  simp only
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with g|g|g|g <;> subst i <;> rfl

theorem launched : Fast.Top (Dual.earlyRow v) 1 (contact v) := by
  intro i
  by_cases l : i<4
  · have g : Solo.low (Dual.earlyRow v)=contact v%2^4 := by
      rw [Dual.earlyRow,Solo.sampleLow]
      exact checked v
    have h := congrArg (fun w : Nat => w.testBit i) g
    simp only [Solo.low,pack _ _ l,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and] at h
    exact h
  by_cases b : i<17
  · obtain ⟨j,rfl⟩ : ∃j:Nat,i=4+j := ⟨i-4,by omega⟩
    have q : Solo.phase v+Solo.date v=Solo.shift+Common.launch v := by
      unfold Solo.phase Solo.date Common.launch Common.start
      rw [Nat.mul_add];omega
    rw [Dual.earlyRow,Solo.rebase _ _ _ (by omega),
      show Tall.base+(1+↑(4+j:Nat)-5)=Tall.base+↑j by omega,Tall.lower _ _ (by omega),q]
    exact middle v.a v.b v.c ⟨j,by omega⟩
  obtain ⟨j,rfl⟩ : ∃j:Nat,i=17+j := ⟨i-17,by omega⟩
  have g : contact v>>>17=Dual.word v := by
    rcases v with ⟨a,u,c⟩
    cases a <;> cases u <;> cases c <;> decide
  rw [show (1:Int)+↑(17+j:Nat)=18+↑j by omega,Dual.start,←Nat.testBit_shiftRight,g]

theorem arrive : run (initial v) (timer v)=stage v := by
  funext i
  by_cases h : i≤d v+25
  · have a := congrFun (Latch.fitted (source v) (timer v) (d v+25) (prepared v)).1 i
    change run (initial v) (timer v) i=(if i≤d v+25 then prepared v i else _) at a
    rw [a,if_pos h,prepared,stage,lay,lay]
    split
    · rfl
    rw [code,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬25≤(i-d v-1).toNat),
      Bool.false_and,Bool.false_or]
  obtain ⟨j,rfl⟩ : ∃j:Nat,i=d v+25+1+↑j := ⟨(i-d v-26).toNat,by omega⟩
  have a := preserved v (timer v) (1+↑j) (by omega)
  rw [view,frame,show shift v+(1+↑j)+↑(timer v)=d v+25+1+↑j by unfold shift;omega] at a
  have p : code v>>>25=contact v := by
    rcases v with ⟨e,f,g⟩
    cases e <;> cases f <;> cases g <;> decide
  rw [a,timing,←Dual.earlyRow,launched,stage,show d v+25+1+↑j=d v+1+↑(25+j:Nat) by omega,
    Tower.Sentry.Canal.upper,←Nat.testBit_shiftRight,p]

theorem landing : Lower (run (initial v) (timer v)) (Latch.origin (timer v) 0) 8 := by
  rw [arrive]
  have h := Corridor.links (lower (d v) 2 (code v)) 6
  rw [show d v-41*↑(6:Nat)=Latch.origin (timer v) 0 by
    unfold d count Latch.origin Latch.distance Tower.Sentry.Canal.site;omega] at h
  exact h

theorem west : Lower (initial v) 0 0 := Latch.initial (n:=0) (landing v)

theorem earlier (i : Nat) (h : i≤timer v) :
    ¬Watched.alarm.fires (run (initial v) i) := Latch.before (landing v) i h

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dock

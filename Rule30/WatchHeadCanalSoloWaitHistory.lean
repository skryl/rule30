import Rule30.WatchHeadCanalSoloWaitStation

/-! Linear replay of the complete physical cone for a long finite
history. Only one extension is needed, since twelve bits of the
initial patch are consumed at each eleven-tick step. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Packet (agree)

def rawStep (w : Nat) := Packet.evolve (join 1 22 0xc2ce6 w) 11 >>> 12
def roll (w : Nat) : Nat → Nat
  | 0 => w
  | m+1 => rawStep (roll w m)
def clear (w : Nat) : Nat → Bool
  | 0 => true
  | m+1 => clear w m && agree 32 (roll w m) A

variable {x : Row} {j : Int} {m n w k : Nat}

theorem stepCone (h : Prefix x j n w) (l : 32≤n) (e : agree 32 w A=true) :
    Prefix (run x 11) (j+1) (n-12) (rawStep w) := by
  have p : Has x (j-22) 22 0xc2ce6 := by
    intro i hi
    rw [h.west _ (by omega),Steer.wall,show j-22+↑i-j=↑i-22 by omega]
    exact (show ∀i : Fin 22,(0xc2ce6:Nat).testBit i.val=Steer.base (↑i.val-22)
      by decide +kernel) ⟨i,hi⟩
  have q := h.packet
  rw [show j=j-22+↑(22:Nat) by omega] at q
  have r := (p.append q).after 11 (m:=12+(n-12)) (by omega)
  obtain ⟨a,_,g⟩ := (h.shorten l e).next Armed.branchA
  refine ⟨g.west,?_⟩
  intro i hi
  rw [rawStep,Nat.testBit_shiftRight,r _ (by omega)]
  congr 1;omega

theorem cone (h : Prefix x j n w) (l : 32+12*k≤n) (e : clear w k=true) :
    ∀u≤k,Prefix (run x (11*u)) (j+↑u) (n-12*u) (roll w u) := by
  induction k with
  | zero =>
    intro u hu
    rw [show u=0 by omega]
    simpa [run,roll]
  | succ k ih =>
    rw [clear,Bool.and_eq_true] at e
    have g := ih (by omega) e.1
    intro u hu
    by_cases a : u≤k
    · exact g u a
    rw [show u=k+1 by omega,Nat.mul_succ,run_add,Int.natCast_succ,←Int.add_assoc,
      show n-12*(k+1)=n-12*k-12 by omega,roll]
    exact stepCone (g k (by omega)) (by omega) e.2

theorem closedQuiet (h : Prefix x j n w) (l : 137≤j)
    (a : 32+12*k≤n) (g : clear w k=true) (b : agree 32 (roll w k) closed=true) :
    Quiet x j := by
  intro t
  by_cases u : t<11*k
  · have p := cone h a g (t/11) (by omega)
    rw [show t=11*(t/11)+t%11 by omega,run_add,p.shield _ 0 (by omega)]
    unfold beatAt Steer.wall Steer.base;congr 2;omega
  have p := (cone h a g k (by omega)).shorten (by omega) b
  have v : Present (run x (11*k)) (j+↑k) true := ⟨p.west,p.packet⟩
  have r := Gate.quiet _ _ (by omega : 11≤j+↑k) v (t-11*k)
  rw [←run_add,show 11*k+(t-11*k)=t by omega] at r
  rw [r]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Wait

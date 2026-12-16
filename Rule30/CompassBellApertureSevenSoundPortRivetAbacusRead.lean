import Rule30.CompassBellApertureSevenSoundPortRivetAbacusReturn

/-! Literal pins and selectors in a moving frame, including the
last instant before each write indicator goes high. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Tally (Data)

def tap (x : Row) (m t : Nat) (r : Int) := x (sender m+↑t+r)
def mark (x : Row) (m t i : Nat) (r : Int) := x (base m i+↑t+r)

structure Primary (x : Row) (p : Data) (m t : Nat) : Prop where
  a : tap x m t 11=(!p.1)
  b : tap x m t 17=p.2
  hi : tap x m t 29=true
  lo : tap x m t 30=false

structure Select (x : Row) (p : Data) (m t : Nat) : Prop where
  none : tap x m t 9=noneHigh p
  both : tap x m t 10=bothHigh p
  hi : tap x m t 29=true
  lo : tap x m t 30=false

structure Flag (x : Row) (m t i : Nat) (u : Bool) : Prop where
  left : mark x m t i 0=(!u)
  right : mark x m t i 2=u
  data : mark x m t i 4=u
  low : ∀r,5≤r → r≤10 → mark x m t i r=false

def Flags (x : Row) (w : Word) (t : Nat) :=
  ∀i : Nat,∀l : i<w.length,Flag x w.length t i w[i]

variable {x : Row} {p : Data} {w : Word} {m t i k n : Nat}

theorem evolveAdd (z i j : Nat) : evolve z (i+j)=evolve (evolve z i) j := by
  induction i generalizing z with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,evolve,ih];rfl

theorem laps {z n : Nat} (h : evolve z n=z) (i j : Nat) :
    evolve z (n*i+j)=evolve z j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,show n*i+n+j=n+(n*i+j) by omega,evolveAdd,h,ih]

theorem Install.sample (h : Install x p w) (l : t≤first w.length) (a b : Nat)
    (r : a+b<64) :
    tap (run x t) w.length t (1+↑a+↑b)=
      (evolve (Tally.lane p >>> a) t).testBit b := by
  have z : Has x (Abacus.sender w.length+1+↑a) (spacing w.length-a) (Tally.lane p >>> a) := by
    intro i v
    rw [Nat.testBit_shiftRight,h.pins _ (by omega)]
    congr 1;omega
  unfold tap
  rw [z.after t (m:=64) (by unfold spacing;omega) _ (by omega)]
  congr 1;omega

theorem Install.read (h : Install x p w) (l : readAt k≤first w.length) :
    Primary (run x (readAt k)) p w.length (readAt k) := by
  have r (b : Nat) (e : b<24) :
      tap (run x (readAt k)) w.length (readAt k) (11+↑b)=
        (evolve (bits p) (offset ((k-1)%7))).testBit b := by
    have a := h.sample l 10 b (by omega)
    rw [show (1:Int)+↑(10:Nat)+↑b=11+↑b by omega] at a
    rw [a]
    exact congrArg (fun z : Nat=>z.testBit b)
      (laps (returns p.1 p.2).1 ((k-1)/7) (offset ((k-1)%7)))
  obtain ⟨a,b,c,d⟩ := frontTable p.1 p.2 ⟨(k-1)%7,by omega⟩
  exact ⟨(r 0 (by decide)).trans a,(r 6 (by decide)).trans b,
    (r 18 (by decide)).trans c,(r 19 (by decide)).trans d⟩

theorem Install.select (h : Install x p w) (l : writeAt w.length i≤first w.length) :
    Select (run x (writeAt w.length i)) p w.length (writeAt w.length i) := by
  have r (b : Nat) (e : b<25) :
      tap (run x (writeAt w.length i)) w.length (writeAt w.length i) (6+↑b)=
        (evolve (extra p) 67).testBit b := by
    have a := h.sample l 5 b (by omega)
    rw [show (1:Int)+↑(5:Nat)+↑b=6+↑b by omega] at a
    rw [a]
    exact congrArg (fun z : Nat=>z.testBit b)
      (laps (returns p.1 p.2).2 (w.length+i) 67)
  obtain ⟨a,b,c,d⟩ := sumTable p.1 p.2
  exact ⟨(r 3 (by decide)).trans a,(r 4 (by decide)).trans b,
    (r 23 (by decide)).trans c,(r 24 (by decide)).trans d⟩

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet

import Rule30.CompassBellApertureSevenSoundPortRivetTally

/-! Each slot is a literal cell, with a separate optional
occupancy cell. The source display needs no tag transition
function. The command times are fixed across all four inputs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally
open Compass.Pulse (Word)

def lane (p : Data) := 0x10be7af8+1024*p.1.toNat+65536*p.2.toNat

structure Start (x : Row) (d : Int) (p : Data) : Prop where
  lower : Lower x d 8
  code : Has x (d+1) 46 (lane p)

def warm : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 11
  | 4 => 12
  | 5 => 13
  | _ => 21

def date (j : Nat) := 26+13*j
def time (k : Nat) :=
  if k<7 then warm k else date ((k-7)/3)+4*((k-7)%3)

def slot (occupied value : Bool) : Word := if occupied then [value] else []

def early (f : Fin 29 → Bool) : Nat → Word
  | 0 => [f 10,f 15,f 22,f 16,f 17]
  | 1 => [f 12,f 13,!f 15,f 16] ++ slot (!f 11) (f 14)
  | 2 => [f 13,f 16,f 15] ++ slot (f 10) (f 19)
  | 3 => [f 22,f 26] ++ slot (!f 20) (f 23)
  | 4 => [f 23] ++ slot (!f 22) (f 10) ++ slot (f 25) (f 11)
  | _ => slot (f 23) (f 13) ++ slot (!f 28) (f 14) ++ [f 25]

def sixth (x : Row) (d : Int) := slot (!x (d+5)) (x (d+1)) ++ [x (d+2)]
def read (x : Row) (d : Int) (k : Nat) : Word :=
  if k<6 then early (fun i=>x (d+1+↑i.val)) k
  else if k=6 then sixth x d
  else if (k-7)%3=0 then [x (d+4)]
  else if (k-7)%3=1 then slot (x d) (x (d-1))
  else [x (d+1),x (d+2)]

def view (x : Row) (d : Int) (k : Nat) := read (run x (time k)) d k
def Aligned (x : Row) (d : Int) (p : Data) :=
  ∀k,Covers p k → view x d k=(current p k).tape

theorem increasing (k : Nat) : time k<time (k+1) := by
  by_cases a : k<7
  · have h : ∀i : Fin 7,time i.val<time (i.val+1) := by decide +kernel
    exact h ⟨_,a⟩
  rw [time,time,if_neg a,if_neg (by omega)]
  unfold date
  omega

theorem views (x : Row) (d : Int) (j : Nat) :
    view x d (turn j)=[run x (date j) (d+4)] ∧
      view x d (turn j+1)=slot (run x (date j+4) d) (run x (date j+4) (d-1)) ∧
      view x d (turn j+2)=[run x (date j+8) (d+1),run x (date j+8) (d+2)] := by
  have q (k : Nat) (l : k<3) : time (turn j+k)=date j+4*k := by
    unfold time turn
    rw [if_neg (by omega),show (7+3*j+k-7)/3=j by omega,show (7+3*j+k-7)%3=k by omega]
  simp only [view,read,turn,if_neg (by omega : ¬7+3*j<6),
    if_neg (by omega : ¬7+3*j=6),if_neg (by omega : ¬7+3*j+1<6),
    if_neg (by omega : ¬7+3*j+1=6),if_neg (by omega : ¬7+3*j+2<6),
    if_neg (by omega : ¬7+3*j+2=6),if_pos (by omega : (7+3*j-7)%3=0),
    if_neg (by omega : ¬(7+3*j+1-7)%3=0),if_pos (by omega : (7+3*j+1-7)%3=1),
    if_neg (by omega : ¬(7+3*j+2-7)%3=0),if_neg (by omega : ¬(7+3*j+2-7)%3=1)]
  exact ⟨by rw [show time (7+3*j)=date j from q 0 (by decide)],
    by rw [show time (7+3*j+1)=date j+4 from q 1 (by decide)],
    by rw [show time (7+3*j+2)=date j+8 from q 2 (by decide)]⟩

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet

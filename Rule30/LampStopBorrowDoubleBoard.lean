import Rule30.LampStopBorrowDouble

/-!
The two control bits determine a six-cell eastern header. The 12n
cells to its west depend only on the operand. Every exterior row
works, including fixed blank tails. The header carries no operand.
-/
namespace Rule30.LampStop.Borrow.Double
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

def Ready (x : Row) (j : Int) (t : Nat) (g h : Bool) (w : List Bool) :=
  Reads x (j-1) t (program w) ∧ ∃y,line x j t=state g h y

def header (j : Int) (x : Row) (g h : Bool) :=
  setup (j+2) (setup (j+4) x (false,!(g ^^ h)) []) (!g,!g) []

def load (j : Int) (x : Row) (g h : Bool) (w : List Bool) :=
  setup j (header j x g h) (false,g) (program w)

theorem finite (j : Int) (x : Row) (g h : Bool) (w : List Bool)
    (i : Int) (f : i<j-12*↑w.length ∨ j+5<i) : load j x g h w i=x i := by
  rw [load,header,outside _ _ _ _ _ (by rw [program_length];omega),
    outside _ _ _ _ _ (by simp;omega),outside _ _ _ _ _ (by simp;omega)]

theorem independent (j : Int) (x y : Row) (g h a b : Bool) (w : List Bool)
    (i : Int) (f : j-12*↑w.length≤i) (p : i<j) :
    load j x g h w i=load j y a b w i := by
  rw [load,load,setup,setup,program_length,if_pos (by omega),if_pos (by omega)]

theorem boot {x : Row} {j : Int} {g h : Bool}
    (a : readAt x (j+1) 0=(false,g)) (b : readAt x (j+3) 0=(!g,!g))
    (c : readAt x (j+5) 0=(false,!(g ^^ h))) :
    line x j 0=state g h true := by
  have l (i : Int) (t : Nat) :
      readAt x (i+2) (t+1)=send (readAt x i t) (readAt x (i+2) t) := by
    have e := localStep x (i+1) t
    rw [show i+1+1=i+2 by omega,show i+1-1=i by omega] at e
    exact e
  have u := l (j+1) 0
  have v := l (j+3) 0
  have z := l (j+3) 1
  rw [show j+1+2=j+3 by omega,a,b] at u
  rw [show j+3+2=j+5 by omega,b,c] at v
  rw [show j+3+2=j+5 by omega,u,v] at z
  rw [line,a,u,z]
  cases g <;> cases h <;> rfl

theorem driven (j : Int) (x : Row) (g h : Bool) (w : List Bool) :
    line (load j x g h w) j 0=state g h true := by
  apply boot (ports j _ _ _)
  · rw [show j+3=j+2+1 by omega]
    unfold header
    rw [readAt,run,Int.natCast_zero,Int.sub_zero,outside j _ _ _ _ (by omega),
      outside j _ _ _ _ (by omega)]
    simpa only [readAt,run,Int.natCast_zero,Int.sub_zero] using
      ports (j+2) (setup (j+4) x (false,!(g ^^ h)) []) (!g,!g) []
  rw [show j+5=j+4+1 by omega]
  unfold header
  rw [readAt,run,Int.natCast_zero,Int.sub_zero,outside j _ _ _ _ (by omega),
    outside j _ _ _ _ (by omega),outside (j+2) _ _ _ _ (by omega),
    outside (j+2) _ _ _ _ (by omega)]
  simpa only [readAt,run,Int.natCast_zero,Int.sub_zero] using
    ports (j+4) x (false,!(g ^^ h)) []

theorem loaded (j : Int) (x : Row) (g h : Bool) (w : List Bool) :
    Ready (load j x g h w) j 0 g h w :=
  ⟨operands _ _ _ _,true,driven _ _ _ _ _⟩

variable {x : Row} {j : Int} {t : Nat} {g h q : Bool} {w : List Bool}

theorem Ready.next (a : Ready x j t g h (q::w)) :
    let r := q ^^ g
    line x j (t+1)=((false,r),(true,!r),(r,r ^^ h)) ∧
    Ready x j (t+6) (carry g q) (carry h r) w := by
  obtain ⟨l,_,f⟩ := a
  obtain ⟨c,b,d⟩ := block l f
  exact ⟨c,d,_,b⟩

theorem Ready.more (u : List Bool) (a : Ready x j t g h (u++w)) :
    Ready x j (t+6*u.length) (last g u) (last h (result g u)) w := by
  induction u generalizing t g h with
  | nil => exact a
  | cons q u ih =>
    rw [List.cons_append] at a
    rw [List.length_cons,show t+6*(u.length+1)=t+6+6*u.length by omega]
    exact ih a.next.2

end Rule30.LampStop.Borrow.Double

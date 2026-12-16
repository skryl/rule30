import Rule30.MarchToggleRound

/-!
Each instruction and storage interval is installed before tick zero.
The rail for an infinite schedule is the pointwise limit of finite
installations. Two common startup passes load the literal bits.
-/
namespace Rule30.MovingReel.March.Toggle
open Echo (route Agree Has)
open Cache (keep)
open Fifo (lane)
open Center.Reverse (word)

open Duo (Instruction start live stored)

abbrev Plan := Nat → Instruction

def skip (p : Plan) (n : Nat) : Plan := fun i=>p (n+i)
def tail (p : Plan) : Plan := skip p 1
def layer (p : Plan) : Nat → Row
  | 0 => fun _=>false
  | n+1 => install (p 0) (layer (tail p) n)

def rail (p : Plan) : Row := fun j=>layer p (-j).toNat j
def boot (p : Plan) (a b : Bool) : Row := fun j=>
  if j<0 then route [keep,keep] (rail p) j else Fifo.seed a b j

structure Ready (p : Plan) (z : Row) (a b : Bool) : Prop where
  west : Echo.West z (rail p)
  data : Has z (live a b)

variable {p : Plan} {k t i : Nat} {z : Row} {a b : Bool}

theorem stable (p : Plan) (h : k≤t) : Agree (layer p k) (layer p t) k := by
  induction k generalizing p t with
  | zero => intro j l g;omega
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t => rw [layer,layer];exact contracts (ih (tail p) (by omega)) (p 0)

theorem approximation (p : Plan) (k : Nat) : Agree (rail p) (layer p k) k :=
  fun j l g=>stable p (show (-j).toNat≤k by omega) j (by omega) g

theorem fixed (p : Plan) : Echo.West (rail p) (install (p 0) (rail (tail p))) := by
  intro j l
  let k := (-j).toNat
  have f := approximation p (k+1) j (by unfold k;omega) l
  rw [layer] at f
  exact f.trans (contracts (approximation (tail p) k) (p 0) j (by unfold k;omega) l).symm

theorem begin (p : Plan) (a b : Bool) : Ready p (station (boot p a b) 2) a b := by
  have w : Echo.West (boot p a b) (route [keep,keep] (rail p)) :=
    fun j l=>by rw [boot,if_pos l]
  have e : word (boot p a b) 0 24=Fifo.source a b := by
    rw [Center.words_equal (y:=Fifo.seed a b) (b:=0)
      (fun _ _=>by rw [boot,if_neg (by omega)])]
    exact Fifo.initial a b
  exact ⟨(Duo.start w e).1,(Duo.start w e).2⟩

theorem independent (p : Plan) (a b u v : Bool) (j : Int) (g : j≠12) (h : j≠11) :
    boot p a b j=boot p u v j := by simp only [boot,Fifo.seed,if_neg g,if_neg h]

theorem input (p : Plan) (a b : Bool) : boot p a b 12=a ∧ boot p a b 11=b :=
  by simp [boot,Fifo.seed]

theorem blank (p : Plan) (a b : Bool) (j : Int) (h : 24≤j) : boot p a b j=false := by
  simp [boot,Fifo.seed,show ¬j<0 by omega,show ¬j<24 by omega,
    show j≠11 by omega,show j≠12 by omega]

theorem Ready.inPlace (h : Ready p z a b) : Echo.West z (install (p 0) (rail (tail p))) :=
  fun j l=>(h.west j l).trans (fixed p j l)

theorem Ready.forward (h : Ready p z a b) :
    Ready (tail p) (next z (p 0)) (!((p 0).op a b)) (b ^^ (p 0).op a b) :=
  let e := round h.inPlace h.data
  ⟨e.1,e.2⟩

theorem Ready.read (h : Ready p z a b) : lane z 1=a ∧ lane z 2=b :=
  let e := Duo.staged h.inPlace h.data
  ⟨e.1,e.2.1⟩

theorem Ready.wait (h : Ready p z a b) (l : i≤(p 0).delay) :
    Has (station z (12+2*i)) (stored b ((p 0).op a b)) :=
  waiting h.inPlace h.data l

end Rule30.MovingReel.March.Toggle

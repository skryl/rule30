import Rule30.GridWirePeres

/-!
A literal gate input can start arbitrarily far from the listener.
An interruption of the period-two column announces the delivery.
The rest of the tape has no restrictions.
-/
namespace Rule30.Grid.Wire.Peres
open Beat (load clock)
open Register (Four read drive above)

def index (m : Nat) := 112*m+5
def put (m : Nat) (p : Data) (w : Digits) : Digits := fun i =>
  let k := index m
  if i<k then false else if i=k then true else if i=k+1 then p.b
  else if i=k+2 then p.c else if i=k+3 then p.d else w (i-(k+4))

structure Packet (w : Digits) (m : Nat) (p : Data) : Prop where
  first : source w 0 (index m)
  b : w (index m+1)=p.b
  c : w (index m+2)=p.c
  d : w (index m+3)=p.d

theorem literal (m : Nat) (p : Data) (w : Digits) :
    Packet (put m p w) m p ∧ ∀ k,put m p w (index m+4+k)=w k := by
  constructor
  · refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
    · intro i l
      simp [put,l]
    all_goals simp (disch := omega) [put]
  intro k
  simp (disch := omega) only [put,if_neg,show index m+4+k-(index m+4)=k by omega]

theorem packet {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) :
    read (load w) (-↑(index m))=initial p := by
  have q (j : Nat) :
      load w (-↑(index m)-↑j)=(clock 0 (-↑(index m+j)) ^^ w (index m+j)) := by
    rw [show -↑(index m)-↑j=(-(↑(index m+j)):Int) by omega,Beat.literal]
  have g := q 1
  have e := q 2
  have f := q 3
  have l := h.first.2
  rw [Nat.zero_add] at l
  have y : index m%7=5 := by unfold index;omega
  rw [h.b,clock,show ((-↑(index m+1):Int)%7).toNat=1 by omega] at g
  rw [h.c,clock,show ((-↑(index m+2):Int)%7).toNat=0 by omega] at e
  rw [h.d,clock,show ((-↑(index m+3):Int)%7).toNat=6 by omega] at f
  change Four.mk (load w (-↑(index m))) (load w (-↑(index m)-↑(1:Nat)))
    (load w (-↑(index m)-↑(2:Nat))) (load w (-↑(index m)-↑(3:Nat)))=initial p
  rw [g,e,f,Beat.literal,l,clock,show ((-↑(index m):Int)%7).toNat=2 by omega]
  simp [initial,Beat.bit]

theorem transfer {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) (n t : Nat) :
    read (run (load w) (112*n+t)) (-↑(index m)+↑(112*n+t:Nat))=drive (initial p) 0 t := by
  have a : above (load w) (-↑(index m)) 0 := (Beat.head h.first).2
  rw [Register.transfer a (by unfold index;omega),packet h,Register.after (register _).1]

theorem port {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) (t : Nat) :
    read (run (load w) (112*m+t)) (↑t-5)=drive (initial p) 0 t := by
  rw [←transfer h m t,show -↑(index m)+↑(112*m+t:Nat)=(↑t-5:Int) by unfold index;omega]

/-- The literal inputs are available again on an actual moving
three-cell register before each 69-tick application. -/
theorem restored {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) (n : Nat) :
    read (run (load w) (112*n+52)) (-↑(index m)+↑(112*n+52:Nat))=raw p := by
  rw [transfer h n 52,(register _).2.1]

theorem crossing {w : Digits} {m : Nat} {p : Data} (h : Packet w m p) :
    read (run (load w) (112*m+6)) 1=⟨true,!p.b,p.c,!(p.c ^^ p.d)⟩ ∧
    read (run (load w) (112*m+7)) 2=⟨false,p.b,!p.c,(p.b || p.c) ^^ p.d⟩ ∧
    read (run (load w) (112*m+8)) 3=stage p ∧
    read (run (load w) (112*m+9)) 4=raw (gate p) := by
  obtain ⟨_,_,a,b,c,d⟩ := register p
  exact ⟨(port h 6).trans a,(port h 7).trans b,(port h 8).trans c,(port h 9).trans d⟩

/-- A one-cell test of the generated XNOR immediately before the
controlled write. Other cells retain their unedited values. -/
theorem intervene {x : Row} {p : Data} (h : read x 3=stage p) (q : Bool) :
    step (DelayWord.replace x 1 q) 1=(p.d ^^ (p.b && q)) := by
  have d : x 0= !(p.b ^^ p.d) := congrArg Four.c h
  have b : x 2= !p.b := congrArg Four.a h
  change localRule (x 0) q (x 2)=_
  rw [b,d]
  exact (show ∀ a b c : Bool,localRule (!(a ^^ b)) c (!a)=(b ^^ (a && c)) by decide) _ _ _

end Rule30.Grid.Wire.Peres

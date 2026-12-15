import Rule30.DoubleTapePentRadixClockWire

/-!
The generated pair 01 has a second reader. A single physical cell
receives the head and the tail a tick apart. Each can be changed
at that cell, with an unrestricted row beyond the certified prefix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Serial
open Two.Feedback Control Routing.Op Rule30.Packet Rule30.Plan.Packed
set_option Elab.async false

def put (a : Bool) (x : Row) : Row := fun j => if j= -252 then a else x j
def second (x : Row) (a : Bool) := run (put a x) 1
def entered (x : Row) (a b : Bool) := put b (second x a)
def lane (x y : Row) := LeftEq (shift x (-260)) (Dense.load [140453] y)
def Released (x y : Row) := Five.Held (shift x (-248)) (Dense.load words y) 2

structure Contact (x y : Row) : Prop where
  head : Has x (-269) 23 3427367
  lower : lane (run x 9) y

variable {x y : Row} {a b : Bool}

private theorem advance (x : Row) (n : Int) :
    Recurrent.frame (shift x (-n)) 1=shift (run x 13) (-(n+6)) := by
  funext j
  change run (fun i => x (i-n)) 13 (j-6)=run x 13 _
  rw [Recurrent.translate]
  congr 1;omega

private theorem first :
    Stride.checkSteps 263 10 27 (join 1 19 434756 (Five.packet 2))
      (Stride.parse "13333")=true := by decide +kernel

private theorem front :
    Stride.checkSteps 3427367 23 29 (join 1 19 402597 263)
      (Stride.parse "31")=true := by decide +kernel

theorem Released.contact (h : Released x y) : Contact (run x 17) y := by
  obtain ⟨u,l⟩ := readied (y:=Dense.load rest y)
    (Dense.shielded (q:=434756) (by decide +kernel)) h.base
  have f : Has (shift x (-248)) (-19) 19 434756 := u
  have e := Stride.sound (f.append h.data) first
  have z : Has (Recurrent.frame (shift x (-248)) 1) 0 10 263 := by
    intro i hi
    rw [e _ hi,Recurrent.frame]
    change run _ 13 (-19+13+↑i)=_
    congr 1;omega
  have l' : LeftEq (Recurrent.frame (shift x (-248)) 1) (Dense.load rest y) := by
    intro j hj
    have d := l j hj
    change run _ 13 (j+13-19)=_ at d
    rw [show j+13-19=j-6 by omega] at d
    exact d
  rw [advance x 248,show (248:Int)+6=254 by decide] at l' z
  obtain ⟨u',l''⟩ := readied (y:=Dense.load [140453] y)
    (Dense.shielded (q:=402597) (by decide +kernel)) l'
  have w : Has (shift (run x 13) (-254)) (-19) 19 402597 := u'
  have v := Stride.sound (w.append z) front
  constructor
  · intro i hi
    rw [v _ hi]
    change run (fun j => run x 13 (j-254)) 4 (-19+4+↑i)=_
    rw [Recurrent.translate,←run_add]
    congr 1;omega
  have k : LeftEq (Recurrent.frame (shift (run x 13) (-254)) 1)
      (Dense.load [140453] y) := by
    intro j hj
    have d := l'' j hj
    change run _ 13 (j+13-19)=_ at d
    rw [show j+13-19=j-6 by omega] at d
    exact d
  rw [advance (run x 13) 254,show (254:Int)+6=260 by decide,←run_add] at k
  rw [lane,←run_add]
  exact k

theorem put_same (h : x (-252)=a) : put a x=x := by
  funext j
  rw [put];split
  · rename_i d;rw [d,h]
  rfl

theorem put_one (h : x (-252)≠a) (j : Int) : put a x j≠x j ↔ j= -252 := by
  rw [put]
  by_cases u : j= -252
  · rw [u];simp [Ne.symm h]
  simp [u]

theorem Contact.read (h : Contact x y) : x (-252)=false :=
  (h.head 17 (by decide)).symm

def raw (a : Bool) := 3427367 ^^^ (a.toNat <<< 17)
def bits (a b : Bool) := (evolve (raw a) 1) ^^^ ((!b).toNat <<< 16)

theorem Contact.first (h : Contact x y) (a : Bool) : Has (put a x) (-269) 23 (raw a) := by
  cases a
  · rw [put_same h.read];exact h.head
  have e := Recurrent.changed h.head 17
  have f : put true x=Recurrent.toggle x (-252) := by
    funext j
    by_cases d : j= -252 <;> simp [d,put,Recurrent.toggle,h.read]
  rw [f];exact e

theorem Contact.next (h : Contact x y) (a : Bool) : second x a (-252)=true := by
  have e := (h.first a).after (m:=21) 1 (by decide)
  exact (e 16 (by decide)).symm.trans (by cases a <;> rfl)

theorem Contact.fifo (h : Contact x y) : x (-252)=false ∧ run x 1 (-252)=true := by
  have e := h.next false
  rw [second,put_same h.read] at e
  exact ⟨h.read,e⟩

theorem Contact.natural (h : Contact x y) : entered x false true=run x 1 := by
  rw [entered,put_same (h.next false),second,put_same h.read]

theorem Contact.last (h : Contact x y) (a b : Bool) :
    Has (entered x a b) (-268) 21 (bits a b) := by
  have e := (h.first a).after (m:=21) 1 (by decide)
  cases b
  · have u : put false (second x a)=Recurrent.toggle (second x a) (-252) := by
      funext j
      by_cases d : j= -252 <;> simp [d,put,Recurrent.toggle,h.next]
    rw [entered,u];exact Recurrent.changed e 16
  rw [entered,put_same (h.next a)]
  cases a <;> exact e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Serial

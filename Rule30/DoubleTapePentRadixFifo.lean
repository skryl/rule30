import Rule30.DoubleTapePentLoop

/-!
One fixed 19-cell operation writes two independently editable
digits three sites apart. Four ticks after the write, one physical
cell presents those digits in order on consecutive ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo
open Two.Feedback Control Routing.Op Rule30.Packet Rule30.Plan.Packed
open Five.Guarded (after_after)
set_option Elab.async false

abbrev Bits := Bool × Bool
def idx (b : Bits) := b.1.toNat+2*b.2.toNat
def pair (s : State) : Bits :=
  [(false,false),(false,false),(false,true),(true,false),(true,true)][s.val]!
def pins (q : State) := pair (label q)
def result (b : Bits) : State := [0,2,1,3][idx b]!
def form (b : Bits) := 1+4*(22+b.1.toNat+8*b.2.toNat)
def next (b : Bits) := [39,34,7,2][idx b]!
def rest := [402597,140453]
def words := 434756::rest
def write (x : Row) := Five.Guarded.after x 12 17
def face (x : Row) := Five.Guarded.after x 1 2

structure Pending (z y : Row) (b : Bits) : Prop where
  word : Has z (-2) 7 (form b)
  tape : LeftEq (face z) (Dense.load rest y)

theorem safe : words.all Dense.safe=true := by decide +kernel

private theorem firstSafe : Dense.safe 434756=true := by decide +kernel
private theorem restSafe : rest.all Dense.safe=true := by decide +kernel

variable {x y z : Row} {s : State} {b a : Bits}

private theorem produced (s : State) :
    Stride.checkSteps (form (pair s)) 7 27 (join 1 19 434756 (Five.packet s))
      (Stride.parse "3333")=true := by decide +revert +kernel

theorem aligned (x : Row) : face (write x)=Recurrent.frame x 1 := by
  rw [face,write,after_after,Three.Cards.recurrent_after]

theorem pending (h : Five.Held x (Dense.load words y) s) : Pending (write x) y (pair s) := by
  obtain ⟨l,e⟩ := readied (y:=Dense.load rest y) (Dense.shielded firstSafe) h.base
  have q : Has x (-19) 19 434756 := l
  have c := Stride.sound (q.append h.data) (produced s)
  constructor
  · intro i hi
    rw [c _ hi,write,Five.Guarded.after,shift,Ruler.frame]
    change run x 12 (-19+12+i)=_
    congr 1;omega
  rw [aligned]
  intro i hi
  have d := e i hi
  change run x 13 (i+13-19)=_ at d
  rw [show i+13-19=i-6 by omega] at d
  exact d

theorem Pending.raw (h : Pending z y b) : z 0=b.1 ∧ z 3=b.2 := by
  have e := (h.word 2 (by decide)).symm
  have f := (h.word 5 (by decide)).symm
  refine ⟨e.trans ?_,f.trans ?_⟩ <;> rcases b with ⟨u,v⟩ <;>
    cases u <;> cases v <;> rfl

/-- Both slots can be replaced, even if the entire region east
of the last guard changes as well. -/
theorem Pending.accept (h : Pending z y b)
    (e : ∀ i≤4, i≠0 → i≠3 → x i=z i) (u : x 0=a.1) (v : x 3=a.2) :
    Pending x y a := by
  constructor
  · have f (k : Fin 7) (p : k.val≠2) (q : k.val≠5) :
        (form a).testBit k.val=(form b).testBit k.val := by
      clear h e u v
      rcases a with ⟨i,j⟩;rcases b with ⟨m,n⟩;decide +revert +kernel
    intro i hi
    by_cases m : i=2
    · subst i
      change _=x 0
      rw [u];rcases a with ⟨l,r⟩;cases l <;> cases r <;> rfl
    by_cases n : i=5
    · subst i
      change _=x 3
      rw [v];rcases a with ⟨l,r⟩;cases l <;> cases r <;> rfl
    rw [e _ (by omega) (by omega) (by omega),←h.word i hi]
    exact f ⟨i,hi⟩ m n
  intro i hi
  rw [←h.tape _ hi,face,face,Five.Guarded.after,Five.Guarded.after,shift,shift,Ruler.frame,Ruler.frame]
  exact light_cone (fun j _ hi' => e j (by omega) (by omega) (by omega))

def pin (right : Bool) : Int := if right then 3 else 0
def flip (right : Bool) (b : Bits) : Bits :=
  if right then (b.1,!b.2) else (!b.1,b.2)

theorem Pending.edit (h : Pending z y b) (right : Bool) :
    Pending (Recurrent.toggle z (pin right)) y (flip right b) := by
  apply h.accept (x:=Recurrent.toggle z (pin right))
  · intro j _ u v
    exact if_neg (by cases right;exact u;exact v)
  · cases right <;> simp [Recurrent.toggle,pin,h.raw.1,flip]
  cases right <;> simp [Recurrent.toggle,pin,h.raw.2,flip]

private theorem lead (b : Bits) (r : Fin 2) :
    agree 6 (Rule30.Packet.evolve (join 1 7 (form b) r.val) 1) (next b)=true := by
  rcases b with ⟨u,v⟩;decide +revert +kernel

theorem Pending.enter (h : Pending z y b) : Has (face z) 0 6 (next b) := by
  let r : Fin 2 := ⟨(z 5).toNat,by cases z 5 <;> decide⟩
  have a : Has z (-2+↑(7:Nat)) 1 r.val := by
    intro i hi
    rw [show i=0 by omega]
    change (z 5).toNat.testBit 0=z 5
    cases z 5 <;> rfl
  have f := ((h.word.append a).after (m:=6) 1 (by decide)).replace
    (Nat.le_refl _) (lead b r)
  intro i hi
  rw [f i hi,face,Five.Guarded.after,shift,Ruler.frame]
  congr 1;omega

private def plan (b : Bits) : Dense.Steps :=
  [[(8,"33133"),(10,"31333")],[(6,"13333"),(9,"31333")],
   [(8,"33313"),(10,"33313")],[(8,"13333"),(8,"13333")]][idx b]!

private theorem checked (b : Bits) :
    Five.check (result b) rest (plan b) 6 (next b)=true := by
  rcases b with ⟨u,v⟩;decide +revert +kernel

theorem Pending.answer (h : Pending z y b) :
    Five.Held (Recurrent.frame (face z) 2) y (result b) :=
  Five.run_all (s:=result b) (qs:=rest) (ps:=plan b) restSafe h.tape h.enter (checked b)

theorem distinct (h : result a=result b) : a=b := by
  rcases a with ⟨u,v⟩;rcases b with ⟨w,r⟩;decide +revert +kernel

def device : Five.Device where
  tape := words
  action s := result (pair s)
  safe := safe
  run := by
    intro x y s h
    have e := (pending (s:=s) (y:=y) h).answer
    rw [aligned,←Recurrent.frame_add] at e
    exact e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo

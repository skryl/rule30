import Rule30.Quad.GliderChoiceTile

/-! A stream of instructions and their physical stations.
The phase shift per station is 42 modulo 46. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet
open Table (Stable)

abbrev Stream := Nat → Pair
def drop (s : Stream) (n : Nat) : Stream := fun i => s (n+i)
def site (j : Int) (i : Nat) := j-9266*↑i
def data : Kind := .mode (true,false)

structure Station (x : Row) (j : Int) (r : Nat) (d : Pair) : Prop where
  front : Block x (j-2753) (.mode d) r
  memory : Block x (j-5506) data (r+2)
  send : Block x (j-9266) .send (r+4)

def Tape (x : Row) (j : Int) (r : Nat) (s : Stream) :=
  ∀ i,Station x (site j i) (r+42*i) (s i)

variable {x y : Row} {j : Int} {r u p t : Nat} {d : Pair} {s : Stream}

theorem Station.align (h : Station x j r d) (e : r%46=u%46) : Station x j u d :=
  ⟨h.front.align e,h.memory.align (by omega),h.send.align (by omega)⟩

theorem Station.keep (h : Station x j r d) (g : Courier.Below y x j) : Station y j r d :=
  ⟨h.front.keep (g.mono (by simp [Kind.width])),h.memory.keep (g.mono (by simp [data,Kind.width];omega)),
   h.send.keep (g.mono (by simp [Kind.width];omega))⟩

theorem Station.seam (h : Station x j r d) : Has x (j-9266) 2 (Table.line (40+r)) := by
  rw [show 40+r=Kind.send.shift+(r+4) by rw [Kind.shift];omega]
  exact h.send.seam

theorem Station.next (h : Station x j r d) (g : Has x j 2 (Table.line (44+r))) :
    Station (frame x 1) j (r+1) d := by
  constructor
  · apply h.front.next
    rw [Kind.width,show j-2753+↑(2753:Nat)=j by omega]
    exact g
  · rw [show r+1+2=r+2+1 by omega]
    apply h.memory.next
    rw [data,Kind.width,show j-5506+↑(2753:Nat)=j-2753 by omega,
      Table.line_eq (s:=(Kind.mode d).shift+r) (by rw [Kind.shift];omega)]
    exact h.front.seam
  rw [show r+1+4=r+4+1 by omega]
  apply h.send.next
  rw [Kind.width,show j-9266+↑(3760:Nat)=j-5506 by omega,
    Table.line_eq (s:=data.shift+(r+2)) (by rw [data,Kind.shift];omega)]
  exact h.memory.seam

theorem Tape.align (h : Tape x j r s) (e : r%46=u%46) : Tape x j u s :=
  fun i => (h i).align (by omega)

theorem Tape.keep (h : Tape x j r s) (g : Courier.Below y x j) : Tape y j r s :=
  fun i => (h i).keep (g.mono (by unfold site;omega))

theorem Tape.head (h : Tape x j r s) : Station x j r (s 0) := by simpa [site] using h 0

theorem Tape.more (h : Tape x j r s) (n : Nat) :
    Tape x (site j n) (r+42*n) (drop s n) := by
  intro i
  rw [drop,show site (site j n) i=site j (n+i) by unfold site;omega,
    show r+42*n+42*i=r+42*(n+i) by omega]
  exact h _

theorem Tape.tail (h : Tape x j r s) : Tape x (j-9266) (r+42) (drop s 1) := by
  simpa [site] using h.more 1

theorem Tape.move (h : Tape x j r s) (g : Has x j 2 (Table.line (44+r))) :
    Tape (frame x 1) j (r+1) s := by
  intro i
  rw [show r+1+42*i=r+42*i+1 by omega]
  apply (h i).next
  cases i with
  | zero => simpa [site] using g
  | succ i =>
    rw [show site j (i+1)=site j i-9266 by unfold site;omega,
      Table.line_eq (s:=40+(r+42*i)) (by omega)]
    exact (h i).seam

theorem Tape.wait (h : Tape x j r s) (g : Stable x j p t) (e : p%46=(44+r)%46) :
    Tape (frame x t) j (r+t) s := by
  induction t with
  | zero => rwa [origin]
  | succ t ih =>
    rw [add,←Nat.add_assoc]
    apply (ih (fun i hi => g i (by omega))).move
    rw [Table.line_eq (s:=p+t) (by omega)]
    exact g _ (by omega)

theorem Tape.quiet (h : Tape x j r s) (g : Stable x j p t) (e : p%46=(44+r)%46) :
    Stable x (j-9266) (40+r) t := by
  intro i hi
  rw [Nat.add_assoc]
  exact (h.wait (t:=i) (fun k hk => g k (by omega)) e).head.seam

theorem drop_add (s : Stream) (n m : Nat) : drop (drop s n) m=drop s (n+m) := by
  funext i
  rw [drop,drop,drop,Nat.add_assoc]

end Rule30.Quad.Glider.Choice

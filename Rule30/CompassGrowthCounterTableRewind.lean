import Rule30.CompassGrowthCounterTableGate

/-!
Read a decision from the resulting row alone. The propagated edge
gives the old width, hence the gate location. Reconstruct the old
unary marker even when the new bit has been overwritten. This uses
left permutivity and the known zero at the old contact.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table
open Ruler (frame)
open Scale.Fresh (Ready)

def pair (z : Row) (r : Int) : Nat → Bool × Bool
  | 0 => (false,false)
  | n+1 =>
    let v := pair z r n
    (if -(n:Int)=r then false else z (-↑n) ^^ (v.1 || v.2),v.1)

def reverse (z : Row) (r : Int) : Row := fun i =>
  if i≤0 then (pair z r ((-i).toNat+1)).1 else false

variable {x z : Row} {r : Int} {s : Int}

theorem recover_pair (a : Ready x s) (d : x r=false)
    (e : ∀ i, i≠r → z i=frame x 1 i) (n : Nat) :
    pair z r n=(x (1-↑n),x (2-↑n)) := by
  induction n with
  | zero =>
    rw [pair,a.high _ (by omega),a.high _ (by omega)]
  | succ n ih =>
    rw [pair,ih,show 1-↑(n+1:Nat)= -(n:Int) by omega,
      show (2:Int)-↑(n+1:Nat)=1-↑n by omega]
    dsimp only
    congr 1
    split
    · rename_i h
      rw [h,d]
    rename_i h
    rw [e _ h,show 1=(0:Nat)+1 from rfl,Pulse.update,Ruler.origin,
      show -(n:Int)+1=1-↑n by omega,show -(n:Int)+2=2-↑n by omega]
    exact (show ∀ b c : Bool, (b ^^ c ^^ c)=b by decide) _ _

theorem recover (a : Ready x s) (d : x r=false)
    (e : ∀ i, i≠r → z i=frame x 1 i) : reverse z r=x := by
  funext i
  rw [reverse]
  split
  · rw [recover_pair a d e,show 1-↑((-i).toNat+1:Nat)=i by omega]
  exact (a.high _ (by omega)).symm

variable {k : Nat} (p : Program k)

def post (u : Window) : Window := ⟨frame u.data 1,u.width+2⟩

def setBit (u : Window) (b : Bool) : Window :=
  ⟨replace (post u).data (output p u) b,(post u).bound⟩

def port (v : Window) := locatePort p (v.width-2)
def bit (v : Window) := v.data (port p v)

def prior (v : Window) : Window :=
  ⟨reverse v.data (port p v),v.width-2⟩

theorem unchanged (u : Window) : setBit p u (signal p u)=post u := by
  unfold setBit
  have e : replace (post u).data (output p u) (signal p u)=(post u).data := by
    funext i
    rw [replace]
    split
    · rename_i h
      rw [h];rfl
    rfl
  rw [e]

variable {p} {u : Window} {c : State k}

theorem Holds.set_ready (h : Holds p c u) (b : Bool) :
    Ready (setBit p u b).data (-↑(u.width+2:Nat)) := by
  obtain ⟨l,r⟩ := h.inside
  obtain ⟨_,g⟩ := h
  have a := (g.ready.after 1).replace_at (show -(u.width:Int)-2*↑(1:Nat)<output p u
    by omega) r b
  rw [show -(u.width:Int)-2*↑(1:Nat)= -↑(u.width+2:Nat) by omega] at a
  exact a

theorem Holds.recovered (h : Holds p c u) (b : Bool) :
    let v := setBit p u b
    v.width=u.width+2 ∧ port p v=output p u ∧ bit p v=b ∧
      (prior p v).data=u.data ∧ Holds p c (prior p v) := by
  let v := setBit p u b
  have a : v.width=u.width+2 := measured (h.set_ready b) (Nat.le_refl _)
  have g : port p v=output p u := by rw [port,a,Nat.add_sub_cancel];rfl
  have e : ∀ i, i≠output p u → v.data i=frame u.data 1 i := by
    intro i l
    simp [v,setBit,replace,l,post]
  have j := h.blank
  obtain ⟨i,f⟩ := h
  have y : prior p v=⟨u.data,u.width⟩ := by
    rw [prior,g,recover f.ready j e,a,Nat.add_sub_cancel]
  change v.width=_ ∧ port p v=_ ∧ bit p v=b ∧ (prior p v).data=_ ∧ Holds p c (prior p v)
  rw [y]
  refine ⟨a,g,?_,rfl,⟨i,f.resize (Nat.le_refl _)⟩⟩
  rw [bit,g]
  simp [v,setBit,replace]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table

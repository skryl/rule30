import Rule30.ForwardLocalWrite

/-!
A complete command from a physical front read through all
successive writes. The same rear scan supplies every rise and
fall. Later writes start at strictly later times, so a used
pair of signals cannot be selected again.
-/
namespace Rule30.ForwardLocal
open Rotor.Front.Pair.Compass
open Queue (launch phase production)
open Pulse (Word)
open CTS (Program Config next halted)
open ForwardSlice (Device device)
open ForwardTandem (item instruction)
open ForwardBounce (Desk coast level date Read point State Tracks)

def Command (d : Nat) (a : Desk) (table : Device) (x y : State) :=
  ∃ bit b, Read (probe d) x.front (some bit) b ∧
    Emit d a (item table x.slot bit) b y.front ∧ y.slot=(x.slot+1)%table.size

variable {d O n : Nat} {a b : Desk} {w r v : Word} {p : Program} {Ready : Desk → Prop}
  {x y z : State} {c : Config p} {table : Device}

theorem Command.unique (f : Fast O d Ready)
    (h : Command d a table x y) (g : Command d a table x z) : y=z := by
  obtain ⟨_,_,m,i,q⟩ := h
  obtain ⟨_,_,m',i',q'⟩ := g
  obtain ⟨e,rfl⟩ := m.unique f.toFollows m'
  obtain rfl := Option.some.inj e
  cases y
  cases z
  exact (State.mk.injEq ..).mpr ⟨i.unique f i',q.trans q'.symm⟩

theorem System.emit (s : System d w a Ready) (g : level 0 w≤level n r)
    (f : Ready b) (h : launch 0 w+b.time=date n r) (v : Word) :
    ∃ y, Emit d a v b y ∧ Ready y ∧ launch 0 w+y.time=date n (r++v) ∧
      level 0 w≤level n (r++v) := by
  induction v generalizing b r with
  | nil =>
    rw [List.append_nil]
    exact ⟨_,.done,f,h,g⟩
  | cons bit v ih =>
    obtain ⟨t,i,j⟩ := s.write g f h bit
    have u := ForwardBounce.point_depth true n r
    have z := ForwardBounce.point_depth true n (r++[bit])
    change launch 0 w+b.time=point true n r at h
    change launch 0 w+t=point true n (r++[bit]) at j
    rw [←h] at u
    rw [←j] at z
    have l := s.fast.move f u (Nat.le_of_lt i.forward) z (ForwardBounce.deeper ..)
    have k : level 0 w≤level n (r++[bit]) := by rw [ForwardBounce.level_put];omega
    obtain ⟨y,m,o,e,p⟩ := ih k l j
    rw [List.append_assoc] at e p
    exact ⟨_,.put i m,o,e,p⟩

abbrev Active (w : Word) (Ready : Desk → Prop) (x : State) (c : Config p) :=
  Tracks (launch 0 w) (level 0 w) Ready x c

theorem System.step (s : System d w a Ready) (h : Active w Ready x c) (g : ¬halted c) :
    ∃ y, Command d a (device p) x y ∧ Active w Ready y (next c) := by
  obtain ⟨q,l,n,r,k,e⟩ := h
  cases c with
  | mk j t =>
    dsimp only at q r k e
    subst j
    cases t with
    | nil => exact False.elim (g rfl)
    | cons bit t =>
      rw [ForwardBounce.level_pop] at k
      obtain ⟨b,m,u,j⟩ :=
        s.fast.toFollows.pop (late:=true) (n:=n) (bit:=bit) (w:=t) l e
      let v := production p (3*n) bit
      obtain ⟨z,e',f,j',k'⟩ := s.emit k u j v
      have turn : next (Config.mk (phase p (3*n)) (bit::t))=
          Config.mk (phase p (3*(n+1))) (t++v) := by
        unfold v
        rw [Nat.mul_succ]
        cases bit <;> simp [next,production] <;> exact Fin.ext (Queue.rotation ..)
      rw [turn]
      refine ⟨⟨z,(x.slot+1)%p.size⟩,⟨bit,b,m,?_,rfl⟩,?_,f,n+1,rfl,k',j'⟩
      · rw [q,instruction];exact e'
      rw [q,Nat.mul_succ]
      exact Queue.rotation p (3*n)

theorem System.advance (s : System d w a Ready) (h : Active w Ready x c)
    (g : Command d a (device p) x y) : Active w Ready y (next c) := by
  have e : ¬halted c := by
    intro u
    obtain ⟨_,r⟩ := Tracks.read h s.fast.toFollows
    obtain ⟨_,_,z,_⟩ := g
    have v := (r.unique s.fast.toFollows z).1
    rw [u] at v
    contradiction
  obtain ⟨_,u,k⟩ := s.step h e
  rw [g.unique s.fast u]
  exact k

end Rule30.ForwardLocal

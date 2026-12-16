import Rule30.WatchHeadCanalTwinNorDialBoot

/-! The last two tag inputs with b=0 have already coalesced by
the fifth command. Three packet states now suffice. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
open Rule30.CyclicScan
open ForwardLoom.Braid (view view_run)
open Meter.Thirteen
open TwinGate.Rail (closes)
open Compass.Pulse (Word)
open Tag (slot)
set_option Elab.async false

def path (p : Two.Data) :=
  if p.2 then if p.1 then Trip.latePath else Trip.earlyPath else Trip.quietPath

def stage (p : Two.Data) (t : Nat) :=
  ((Trip.send (bits p) :: path p)[t]?).getD Trip.quiet

def middle (x : Row) : Nat → Word
  | 0 => [x 25] ++ slot (x 23) (x 22) ++ slot (x 23) (x 1)
  | 1 => [x 26,x 2] ++ slot (x 23) (x 1) ++ slot (x 23) (x 2)
  | 2 => slot (x 23) (x 2) ++ slot (x 23) (x 1) ++ slot (x 27) (x 2)
  | 3 => slot (x 22) (x 3) ++ slot (x 22) (x 1) ++ slot (x 23) (x 1)
  | 4 => [x 21] ++ slot (x 22) (x 4)
  | _ => [x 21] ++ slot (x 26) (x 1)

def Panel (x : Row) (p : Two.Data) :=
  Lower x 0 1 ∧ (Trip.send (bits p)).holds x 0

variable {x : Row} {d : Int} {p : Two.Data} {i : Nat}

theorem Start.panel (h : Start x d p) : Panel (run (view x d) 164) p := by
  have a := Trip.emit h
  rw [view_run]
  refine ⟨?_,?_⟩
  · intro j
    rw [view,show d+(0-↑j)=d-↑j by omega];exact a.lower j
  obtain ⟨v,g,t⟩ := a.holds
  refine ⟨v,g,?_⟩
  intro j l
  rw [view,show d+(0+1+↑j)=d+1+↑j by omega];exact t j l

theorem accepted (p : Two.Data) :
    check 1 (Trip.send (bits p)) (path p)=true ∨
    closes 1 (Trip.send (bits p)) (path p)=true := by
  rcases p with ⟨a,b⟩
  cases b
  · exact Or.inr Trip.quiet_checked
  cases a
  · exact Or.inl Trip.early_checked
  exact Or.inl Trip.late_checked

theorem Panel.frame (h : Panel x p) (l : i≤(path p).length) :
    Lower (run x i) 0 (1+i) ∧ (stage p i).holds (run x i) 0 :=
  Tag.walk h.1 h.2 (accepted _) l

theorem chosen : ∀a b : Bool,∀i : Fin 6,
    let p := (a,b)
    let r := stage p i.val
    i.val≤(path p).length ∧ 27≤r.width ∧ ∀v∈r.free,
      middle (fun j => (r.val v).testBit (j.toNat-1)) i.val=
        (Split.current p (5+i.val)).tape := by decide +kernel

theorem Panel.read (h : Panel x p) (e : i<6) :
    middle (run x i) i=(Split.current p (5+i)).tape := by
  obtain ⟨l,w,t⟩ := chosen p.1 p.2 ⟨i,e⟩
  dsimp only at l w t
  obtain ⟨_,v,hv,q⟩ := h.frame l
  change 27≤(stage p i).width at w
  have a (j : Int) (r : 0<j) (u : j≤27) :
      run x i j = ((stage p i).val v).testBit (j.toNat-1) := by
    have g := q (j.toNat-1) (by omega)
    rw [show (0:Int)+1+↑(j.toNat-1:Nat)=j by omega] at g
    exact g.symm
  rw [←t v hv]
  have b : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [middle,a 1 (by decide) (by decide),a 2 (by decide) (by decide),
      a 3 (by decide) (by decide),a 4 (by decide) (by decide),a 21 (by decide) (by decide),
      a 22 (by decide) (by decide),a 23 (by decide) (by decide),a 25 (by decide) (by decide),
      a 26 (by decide) (by decide),a 27 (by decide) (by decide)] <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial

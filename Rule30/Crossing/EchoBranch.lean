import Rule30.Crossing.EchoMap

/-!
One operation. Two possible future pairs are specified in the initial
instruction. The late NAND ray physically selects one of them, with
no alteration to the unread continuation. The selected pair has the
same full fourteen-cell format as the old pair.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def load (p : Table) (y : Row) :=
  extract.load ((first p).load ((middle p).load (terminal.load (terminal.load y))))

def delivery (x : Row) (p : Table) (l r : Bool) := relay (send x l r) p
def previous (x : Row) (p : Table) (l r : Bool) :=
  before (terminal.turn (progress (send x l r) p))
def advance (x : Row) := atSite (front x 75) (-120)

variable {x y : Row} {s : Pair} {p : Table}

theorem ordinary (x : Row) (p : Table) : delivery x p false false = advance x := by
  rw [delivery,clean_send,relay,progress]
  simp only [Connect.turn_eq,Connect.local_eq,←combine]
  funext i
  unfold atSite
  change front x 75 (-26+(-24+(-22+(-24+(-24+i))))) = _
  rw [advance,atSite]
  congr 1;omega

theorem preload (x : Row) (p : Table) :
    previous x p false false = atSite (front x 62) (-120) := by
  rw [previous,clean_send,before,progress]
  simp only [Connect.turn_eq,Connect.local_eq,←combine]
  funext i
  unfold atSite
  change front x 62 (-26+(-24+(-22+(-24+(-24+i))))) = _
  congr 1;omega

private theorem loaded {o : Op} (safe : Protected o)
    (h : Same x (o.load y) 0) : o.Present x ∧ Same (o.turn x) y 0 := by
  obtain ⟨p,z⟩ := Banks.loaded safe y
  have a := Op.Present.other p h
  exact ⟨a,fun i hi => (safe a h i hi).trans (z i hi)⟩

theorem supplied (h : Same x (load p y) 0) (l r : Bool) :
    extract.Present x ∧ Present (send x l r) p ∧ Same (delivery x p l r) y 0 := by
  have a := loaded safe h
  have b := loaded (safe_first p) (x:=send x l r)
    (y:=(middle p).load (terminal.load (terminal.load y)))
    (fun i hi => (protected_send x l r i hi).trans (a.2 i hi))
  have d := loaded (safe_middle p) b.2
  have e := loaded safe_final d.2
  have f := loaded safe_final e.2
  exact ⟨a.1,⟨b.1,d.1,e.1,f.1⟩,f.2⟩

theorem restored (h : Same x (load p y) 0) : Same (advance x) y 0 := by
  rw [←ordinary x p]
  exact (supplied h false false).2.2

private theorem before_full (h : terminal.Present x) : Switch.bank (before x) true true := by
  have q := (h.after (m:=6) 2 (by decide)).replace (m:=6)
    (b:=Switch.packet true true) (by decide) (by decide +kernel)
  intro i hi
  rw [q _ hi,before,atSite,front]
  congr 1;change -(24:Int)+_+_=_;omega

/-- The sender and successor depend on the actual left result, even
when the other late cell is edited independently. -/
theorem branch (h : Same x (load p y) 0) (z : State x s) (l r : Bool) :
    let q := value s ^^ l
    pair (edit x l r) q (s.2 ^^ r) ∧
    Switch.bank (send x l r) true q ∧
    Switch.bank (previous x p l r) true true ∧
    State (delivery x p l r) (choose p q) ∧
    Same (delivery x p l r) y 0 := by
  obtain ⟨m,a,b⟩ := supplied h l r
  have d := z.sender m l r
  exact ⟨z.edited l r,d,before_full a.2.2.2,a.route d,b⟩

theorem moves (h : Same x (load p y) 0) (z : State x s) :
    Switch.bank (atSite (front x 62) (-120)) true true ∧
    State (advance x) (choose p (value s)) ∧ Same (advance x) y 0 := by
  have q := (branch h z false false).2.2
  rw [ordinary,preload,Bool.xor_false] at q
  exact q

/-- A direct substitution at the late NAND site selects either
specified successor. The two substituted copies agree outside that
one site, at which they have opposite values. -/
def select (x : Row) (s : Pair) (p : Table) (v : Bool) :=
  delivery x p (value s ^^ v) false

theorem forced (h : Same x (load p y) 0) (z : State x s) (v : Bool) :
    State (select x s p v) (choose p v) ∧ Same (select x s p v) y 0 := by
  have q := (branch h z (value s ^^ v) false).2.2.2
  rw [show (value s ^^ (value s ^^ v))=v by simp] at q
  exact q

theorem same_late (x : Row) (s : Pair) (v : Bool) (i : Int) (hi : i ≠ 0) :
    edit x (value s ^^ v) false i = second x i := by
  simp [edit,Double.change,Switch.tap,hi]

theorem set_late (z : State x s) (v : Bool) : edit x (value s ^^ v) false 0 = v := by
  simpa using (z.edited (value s ^^ v) false).1

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo.Path

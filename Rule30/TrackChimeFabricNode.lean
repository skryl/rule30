import Rule30.TrackChimeFabricProcessor

/-! Compile the triangular circuit into nearest-neighbor communication.
A record travels east with the ray. A message moves vertically.
Column D stays fixed and records each arriving reference sample. -/
namespace Rule30.TrackChime.Fabric
open HiddenTile.Ivy.Fifo (Word cursor)
set_option Elab.async false
set_option maxHeartbeats 400000

structure Node (p : CTS.Program) where
  anchor : Bool
  color : Fin 3
  flag : Sieve.Flag
  after : Memory p
  out : Port p
  fire : Bool

inductive Layer (p : CTS.Program) where
  | sea
  | stock (r : Memory p)
  | working (v : Node p)

instance (p : CTS.Program) : Small (Node p) := by
  refine onto (fun z : Bool × Fin 3 × Sieve.Flag × Memory p × Port p × Bool =>
    Node.mk z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) ?_
  intro a
  exact ⟨(a.anchor,a.color,a.flag,a.after,a.out,a.fire),rfl⟩

instance (p : CTS.Program) : Small (Layer p) := by
  refine onto (fun z : Option (Sum (Memory p) (Node p)) => match z with
    | none => Layer.sea
    | some (.inl r) => .stock r
    | some (.inr a) => .working a) ?_
  intro a
  cases a with
  | sea => exact ⟨none,rfl⟩
  | stock r => exact ⟨some (.inl r),rfl⟩
  | working v => exact ⟨some (.inr v),rfl⟩

def trigger {p : CTS.Program} : Layer p → Bool
  | .working v => v.fire
  | _ => false

def place {p : CTS.Program} (root : Bool) (d : Fin 3) (g : Sieve.Flag) (r : Memory p)
    (x : Port p) : Node p :=
  let v := compute r d g x
  ⟨root,d,g,v.1,v.2.1,v.2.2⟩

def update (p : CTS.Program) (west here : Layer p) (b : Bool) : Layer p :=
  match west,here with
  | .sea,_ => .sea
  | .stock r,.working h =>
    if h.anchor then .working (place true h.color ⟨b,false,true,0,b⟩ r h.out) else .stock r
  | .stock r,_ => .stock r
  | .working v,.working h =>
    .working (place false v.color (Sieve.cross v.flag h.flag b) v.after h.out)
  | .working v,_ =>
    .working (place false v.color (Sieve.enter v.flag b) v.after (true,cursor p 0))

variable (p : CTS.Program) (w : Word) (n u : Nat)

def installed : Node p :=
  ⟨decide (n=0),Sieve.residue (Sieve.rim p w),Sieve.lamp p w n u,memory p w (n+1) u,
    port (input p w (u+1)) n,sound p w n u⟩

theorem operates :
    place (decide (n=0)) (Sieve.residue (Sieve.rim p w)) (Sieve.lamp p w n u)
      (memory p w n u) (port (input p w u) n)=installed p w n u := by
  simp only [place,computed,installed]

theorem tap :
    update p (.working (installed p w n (u+1))) (.working (installed p w (n+1) u))
      (Sieve.raw (Cone.row p w) (Sieve.rim p w) (n+1) (u+1))=
    .working (installed p w (n+1) (u+1)) := by
  exact congrArg Layer.working (operates p w (n+1) (u+1))

theorem openEast :
    update p (.working (installed p w n 0)) .sea
      (Sieve.raw (Cone.row p w) (Sieve.rim p w) (n+1) 0)=
    .working (installed p w (n+1) 0) := by
  have f := operates p w (n+1) 0
  rw [worldInput] at f
  exact congrArg Layer.working f

theorem renew :
    update p (.stock (format p w (u+1))) (.working (installed p w 0 u))
      (run (Cone.row p w) (u+1) (Sieve.rim p w))=
    .working (installed p w 0 (u+1)) := by
  have f := operates p w 0 (u+1)
  rw [firstRay,Sieve.lamp,Sieve.reference] at f
  exact congrArg Layer.working f

end Rule30.TrackChime.Fabric

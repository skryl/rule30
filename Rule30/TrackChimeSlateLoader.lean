import Rule30.TrackChimeSlateResult

/-! Two finite startup chains on rays from D through −6. Their
output at column n−5 and tick n+2 enters the four-cell circuit.
Before tick zero only the finite loader states need initialization. -/
namespace Rule30.TrackChime.Slate
open HiddenTile.Ivy.Fifo (Word)
open Divider (Wire Part origin)
open Fabric (Pair lay)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Counter := Fin 8 × Bool
abbrev Stage := Pair × Counter × Counter

theorem small : Fabric.Small Stage := inferInstance

def update (c : Counter) (b : Bool) : Counter :=
  (Fabric.inc 7 c.1 b,c.2 || b)

def pass (o : Option Part) (c : Counter) (b : Bool) : Bool :=
  match o with
  | none => b
  | some .halve => b && decide (c.1.val%2=0)
  | some .skip => b && c.2
  | some (.data v) => b && decide (c.1.val=Snap.letter v)

def atPulse (f : Wire) (n : Nat) : Counter :=
  (Divider.slot f 8 (by decide) n,decide (0<Divider.tally f n))

def filter (o : Option Part) (f : Wire) : Wire :=
  match o with
  | none => f
  | some a => Snap.part f a

theorem clock (f : Wire) (n : Nat) :
    update (atPulse f n) (f n)=atPulse f (n+1) := by
  refine Prod.ext (Fin.ext (Divider.localSlot f 8 (by decide) n).symm) ?_
  simp only [update,atPulse,Divider.tally]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  cases f n <;> simp [Bool.toNat]

theorem accepted (o : Option Part) (f : Wire) (n : Nat) :
    pass o (atPulse f n) (f n)=filter o f n := by
  cases o with
  | none => rfl
  | some p =>
    cases p with
    | halve =>
      simp only [pass,atPulse,Divider.slot,filter,Snap.part,Divider.choose,
        Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
    | skip => rfl
    | data => rfl

def partway (xs : List Part) (u : Nat) := Snap.assemble (xs.take (2*u))

theorem extend (xs : List Part) (i : Nat) :
    Snap.assemble (xs.take (i+1))=filter xs[i]? (Snap.assemble (xs.take i)) := by
  rw [List.take_succ,Snap.assemble,List.foldl_append]
  cases xs[i]? <;> rfl

theorem split (xs : List Part) (u : Nat) :
    partway xs (u+1)=filter (lay xs u).2 (filter (lay xs u).1 (partway xs u)) := by
  rw [partway,show 2*(u+1)=2*u+1+1 by omega,extend,extend]
  rfl

def localStep (s : Stage) (x : Bool) : Stage × Bool :=
  let b := pass s.1.1 s.2.1 x
  ((s.1,update s.2.1 x,update s.2.2 b),pass s.1.2 s.2.2 b)

def loadedAt (xs : List Part) (u n : Nat) : Stage :=
  let a := lay xs u
  let f := partway xs u
  (a,atPulse f n,atPulse (filter a.1 f) n)

theorem tick (xs : List Part) (u n : Nat) :
    localStep (loadedAt xs u n) (partway xs u n)=
      (loadedAt xs u (n+1),partway xs (u+1) n) := by
  simp only [localStep,loadedAt,clock,accepted,split]

variable (p : CTS.Program) (w : Word)

def widthChain := List.replicate (origin p w) Part.halve

theorem begins (n : Nat) : partway (widthChain p w) (origin p w) n=start p w n := by
  rw [partway,widthChain,List.take_of_length_le (by rw [List.length_replicate];omega),
    Snap.assemble,Snap.binary]
  change Divider.assemble _ _=_
  apply Bool.eq_iff_iff.mpr
  rw [start,decide_eq_true_eq,(Divider.every _).2]
  simp only [Nat.zero_add]
  exact ⟨fun ⟨k,h⟩ => ⟨k,by rw [h,Nat.mul_comm]⟩,fun ⟨k,h⟩ => ⟨k,by rw [h,Nat.mul_comm]⟩⟩

def inject (q x : Bool) : Message p :=
  (if q then some ⟨0,Snap.positive p⟩ else none,x)

theorem opened (n : Nat) :
    inject p (partway (widthChain p w) (origin p w) n)
      (partway (Divider.parts p w) (origin p w) n)=message p w 0 n := by
  rw [begins,partway,List.take_of_length_le (Divider.capacity p w)]
  rfl

def point (u n : Nat) : Int × Int := (↑n-5,↑n+↑u-↑(origin p w)+2)

theorem coordinates (u n : Nat) :
    point p w (u+1) n=((point p w u n).1,(point p w u n).2+1) ∧
    point p w u (n+1)=((point p w u n).1+1,(point p w u n).2+1) ∧
    point p w (origin p w) n=((n:Int)-5,(n:Int)+2) := by
  simp only [point,Prod.mk.injEq]
  repeat first | constructor | rfl | omega

theorem startSpan (u n : Nat) (h : (point p w u n).2=0) :
    -5≤(point p w u n).1 ∧ (point p w u n).1≤↑(Sieve.rim p w) := by
  have e : origin p w=Sieve.rim p w+7 := rfl
  simp only [point] at h ⊢
  omega

end Rule30.TrackChime.Slate

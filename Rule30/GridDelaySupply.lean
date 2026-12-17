import Rule30.GridDelayReservoir

/-!
Two literal inputs determine a signed offset, a third word generates
the direction bit and an additional delay. The clocks come from one
finite row. Every nonnegative lap count is possible. The five receiver
cells and one extra high at the very end are independent of the inputs.
-/
namespace Rule30.Grid.DelayWord.Supply
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)
open HiddenTile (Strip)
open Increment (Digit)

def width0 (x v : Word) := Order.size x.length+Drift.width0 v
def body (x u v : Word) := Order.code x u++Drift.prelude v
def route (x u v : Word) (k : Nat) := Order.code x u++Drift.visit v k
def baseRow (x u v : Word) : Row := fun i =>
  if i<0 then Drift.west i else
    place (fun _ => false) (width0 x v) (program (body x u v)) i

def time (x u v : Word) (k : Nat) :=
  Drift.arrival v k+37536*Order.units x.length+34*Order.score0 x u

theorem outer (x u v : Word) (i : Int) (h : ↑(width0 x v)+957≤i) :
    baseRow x u v i=false := by
  rw [baseRow,if_neg (by omega),upper _ _ _ h]

theorem shape (x u v : Word) (e : x.length=u.length) :
    width (program (body x u v))=width0 x v ∧ offset (program (body x u v))%34=0 := by
  obtain ⟨w,o,_⟩ := Order.finite_size x u e
  obtain ⟨p,d,_⟩ := Drift.dimensions v
  rw [body,show program (Order.code x u++Drift.prelude v)=
    program (Order.code x u)++program (Drift.prelude v) from List.flatMap_append,
    width_add,offset_add,w,o,p]
  exact ⟨rfl,by omega⟩

theorem built (x u v : Word) (e : x.length=u.length) (k : Nat) :
    Loaded (baseRow x u v) (width0 x v) (program (route x u v k)) := by
  obtain ⟨w,p⟩ := shape x u v e
  have z := loaded (fun _ => false) (width0 x v) (program (body x u v))
  constructor
  · rw [route,Drift.visit,←List.append_assoc,←body,
      show program (body x u v++Drift.route k)=
        program (body x u v)++program (Drift.route k) from List.flatMap_append]
    apply Drift.join
    · apply Scale.congruent z.1
      intro i l _
      rw [w] at l
      rw [baseRow,if_neg (by omega)]
    rw [w,Int.sub_self]
    apply Cold.adjust (p:=17) _ (by omega)
    apply Scale.congruent (Drift.repeated [] k)
    intro i _ l
    rw [(Drift.exterior [] i).1 l,baseRow,if_pos l]
  intro i h
  rw [baseRow,if_neg (by omega)]
  exact z.2 _ h

private theorem plus (a b : Script) : base (a++b)=base a+base b := by
  induction a with
  | nil => simp [base]
  | cons c a ih => rw [List.cons_append,base,base,ih,Nat.add_assoc]

theorem schedule (x u v : Word) (e : x.length=u.length) (k : Nat) :
    ↑(width0 x v)-↑(width (program (route x u v k)))=Drift.ray k ∧
    offset (program (route x u v k))%34=0 ∧
    state (program (route x u v k)) false=Drift.direction v ∧
    duration (program (route x u v k)) false=time x u v k := by
  obtain ⟨w,o,b⟩ := Order.finite_size x u e
  obtain ⟨p,d,f⟩ := Drift.placeAt v k
  have h : value (Order.code x u) false=false := by
    rw [Order.flips_parity,(Order.sum x u e).2.2,if_pos (by omega)]
  rw [(Weave.read ..).1,(Weave.read ..).2,route,value_add,h,plus,b,Balance.add,h,
    show program (Order.code x u++Drift.visit v k)=program (Order.code x u)++
      program (Drift.visit v k) from List.flatMap_append,width_add,offset_add,w,o,
    time,Drift.arrival,(Weave.read ..).2]
  rw [(Weave.read ..).1] at f
  unfold width0 Order.score0
  exact ⟨by omega,by omega,f,by omega⟩

def Contact (y : Row) (t : Nat) (s : Bool) :=
  (∀ i<t, Strip (frame y i) 0 2 (pair (17+i))) ∧ pulse (frame y t) 0 s

def mount (y : Row) (a : Digit) : Row :=
  fun i => if i<0 then Reservoir.ref a i else y i

def row (x u v : Word) (k : Nat) (a : Digit) :=
  mount (atCut (baseRow x u v) (Drift.ray k)) a

theorem edge (y : Row) (a : Digit) : Center.Edge (mount y a) (-6) := by
  constructor
  · rw [mount,if_pos (by decide)];exact (Reservoir.edge a).1
  intro i h
  rw [mount,if_pos (by omega)]
  exact (Reservoir.edge a).2 _ h

def extent (x v : Word) (k : Nat) := width0 x v+957+49104*k

theorem blank (x u v : Word) (k : Nat) (a : Digit) :
    Pulse.Blank (row x u v k a) (extent x v k) := by
  intro i h
  rw [row,mount,if_neg (by omega),atCut,outer _ _ _ _ (by
    unfold Drift.ray;unfold extent at h;omega)]

theorem east (y : Row) (a : Digit) (t : Nat) (j : Int) (h : 0≤j) :
    frame (mount y a) t j=frame y t j :=
  Ruler.same (a:=0) (fun i l => by rw [mount,if_neg (by omega)]) t j h

theorem ready (x u v : Word) (e : x.length=u.length) (k : Nat) (a : Digit) :
    Contact (row x u v k a) (time x u v k) (Drift.direction v) := by
  obtain ⟨w,p,f,d⟩ := schedule x u v e k
  have b := built x u v e k
  have l := outer x u v _ (Int.le_refl _)
  constructor
  · intro i h
    have z := b.idle l (t:=i) (by omega)
    rw [w,pair,show (17+offset (program (route x u v k))+i)%34=(17+i)%34 by omega] at z
    intro j g
    rw [row,east _ _ _ _ (by omega),Reservoir.translate,Int.zero_add]
    exact z _ g
  have z := built x u v e (k+1)
  rw [route,Drift.visit,Drift.route,←List.append_assoc,←List.append_assoc,
    show program ((Order.code x u++Drift.prelude v++Drift.route k)++Drift.lap)=
      program (Order.code x u++Drift.prelude v++Drift.route k)++program Drift.lap from
        List.flatMap_append, List.append_assoc,←Drift.visit,←route] at z
  have h := z.cross l
  rw [w,d,f] at h
  intro i g
  rw [row,east _ _ _ _ (by omega),Reservoir.translate,Int.zero_add]
  exact h.2 _ g

end Rule30.Grid.DelayWord.Supply

import Rule30.CopperDamaskField

/-! A single live carry selects exactly one rail. Inside that rail each raw bit is an arbitrary function of the carry, the corresponding first-pass parity and the local letter. -/
namespace Rule30.Copper.Damask
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Twill (delta Lens display restore early last running cell gate acc)
set_option Elab.async false

variable {α : Type} (k : Kit α)

def row (w : List α) := board (script k w) .first
def path (w : List α) (e : Bool) := running (script k w) (lead w.length) e
def lamp (n : Nat) (r : Nat → Row) (b : Bool) (i j : Nat) :=
  cell r (width k n) (startOf n ((ports n k.n).idxOf (b,i,j)))

theorem emit (w : List α) (e b : Bool) {i j : Nat} (hi : i<w.length) (hj : j<k.n) :
    lamp k w.length (path k w e) b i j=
      (((choice k false w ^^ e)==b) && ask k w b i j (acc k.flag (w.take (i+1)))) := by
  obtain ⟨u,v,d,l⟩ := splitAt (present (b:=b) hi hj)
  let f := ask k w b i j
  let a := feed k w i
  let t := Twill.restore (view f)::(a.map delta++[undo f,delta (!b)]++put k w v)
  have z : head k w++(put k w u++start b f a)++display (view f)::t=script k w := by
    rw [script,d]
    have q : put k w (u++(b,i,j)::v)=put k w u++query b f a++put k w v := by
      rw [put,List.flatMap_append,List.flatMap_cons,List.append_assoc];rfl
    rw [q]
    simp only [query,t,gate,List.append_assoc,List.cons_append,List.nil_append]
  have m := both (head k w) (put k w u++start b f a) t (view f) (by rw [headSize];omega)
    _ e (result k w)
  dsimp only at m
  rw [z,size,List.length_append (as:=head k w),List.length_append (as:=put k w u),headSize,
    putSize,startSize,l,List.foldl_append,neutral,emits] at m
  unfold a at m
  rw [feedSize,fed,←Nat.add_assoc] at m
  exact m

theorem emitted (u : List α) (x : α) (v : List α) (e b : Bool)
    {j : Nat} (hj : j<k.n) :
    let w := u++x::v
    lamp k w.length (path k w e) b u.length j=
      (((choice k false w ^^ e)==b) && k.bit x b j (acc k.flag u ^^ k.flag x)) := by
  dsimp only
  rw [emit k _ e b (by simp) hj,ask,List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self,List.getElem?_cons_zero,
    show (u++x::v).take (u.length+1)=u++[x] by rw [show u++x::v=(u++[x])++v by simp, List.take_left' (by simp : (u++[x]).length=u.length+1)],
    Twill.accJoin,Twill.accOne]
  rfl

theorem carry (w : List α) :
    run (row k w) (tick (lead w.length)) (place (width k w.length) (lead w.length)+4)=
      choice k false w := by
  have g := (Skein.indicators (head k w) (put k w (ports w.length k.n))).1
  rw [←script,size,headSize,result] at g
  rw [row,lead,g]
  cases choice k false w <;> decide

end Rule30.Copper.Damask

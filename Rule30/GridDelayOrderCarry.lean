import Rule30.GridDelayOrderBound
import Rule30.GridDelayOrderMemory

/-!
The parity is a physical intermediate cell. On the tail every
completed lap regenerates the entire pulse. Arbitrary changes above
its 34-cell tip cannot change the future leading edges. A separate
diagnostic advances the pulse by any available multiple of 34
ticks by replacing that tip alone.
-/
namespace Rule30.Grid.DelayWord.Order
open ForwardLoom ForwardLoom.Weave
open Ruler (frame)
open Drift (route ray)

theorem generated (x y u : Word) (h : (x++y).length=u.length) :
    let n := (x++y).length
    let p := program (emit true 1 x)
    let t := duration p false
    let r := ↑(size n)-↑(width p)-move n
    run (row (x++y) u) t (r+1+↑t)=(!running false x) := by
  obtain ⟨v,p⟩ := written true 1 x y
  have a := complete (x++y) u h 0
  have q : ∃ b, program (stage (x++y) u 0)=program (emit true 1 x)++b := by
    simp only [stage,code,p,program,List.flatMap_append,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨b,e⟩ := q
  rw [e] at a
  have g := (a.cross (native_blank (x++y) u _ (Int.le_refl _))).2 1 (by decide)
  have bit (s : Bool) : (tip s).testBit 1=(!s) := by cases s <;> rfl
  rw [bit,(Weave.read ..).1,emitted,frame] at g
  dsimp only
  rw [row,shifted]
  rw [←g]
  congr 1
  omega

theorem hot (x u : Word) (h : x.length=u.length) (k : Nat) :
    pulse (frame (native x u) (eta x u k)) (ray k) false := by
  have g := (complete x u h k).arrive (native_blank x u _ (Int.le_refl _))
  obtain ⟨w,_,t⟩ := time x u h k
  have a := (sum x u h).2.2
  have z : value (code x u) false=false := by
    rw [flips_parity,a,if_pos (by omega)]
  rw [w,t,(Weave.read ..).1,stage,value_add,z,(Drift.path false k).1] at g
  exact g

theorem extend (k m : Nat) : route (k+m)=route k++route m := by
  induction m with
  | zero => rw [Nat.add_zero,route,List.append_nil]
  | succ m ih => rw [Nat.add_succ,route,ih,route,List.append_assoc]

theorem waiting (x u : Word) (h : x.length=u.length) (k m t d : Nat)
    (a : t+34*d=eta x u k) :
    Cold (frame (native x u) t) (ray k) 2 (program (route m)) := by
  have n := complete x u h (k+m)
  rw [stage,extend,←List.append_assoc,show program (code x u++route k++route m)=
    program (stage x u k)++program (route m) from List.flatMap_append] at n
  obtain ⟨w,q,r⟩ := time x u h k
  have f := suffix n.1
  rw [w] at f
  have z : Cold (native x u) (ray k) 17 (program (route m)) := f.adjust (by omega)
  have c := z.wait (t:=t) fun v hv => by
    have b := (complete x u h k).idle (t:=v) (native_blank x u _ (Int.le_refl _)) (by omega)
    rw [w,pair,show (17+offset (program (stage x u k))+v)%34=(17+v)%34 by omega] at b
    exact b
  apply c.adjust
  unfold eta at a
  omega

def Continues (y : Row) (j : Int) (m : Nat) :=
  let r := j-49104*↑m
  (∀ t<37774*m, frame y t r=(pair (2+t)).testBit 0) ∧
    pulse (frame y (37774*m)) r false

theorem future {y : Row} {j : Int} {m : Nat}
    (g : Cold y j 2 (program (route m))) (a : pulse y j false) : Continues y j m := by
  have z : Hot y j false (program (route m)) := ⟨g,a⟩
  obtain ⟨v,s,w,p,b⟩ := Drift.path false m
  have d := (Weave.read (route m) false).2
  rw [s,b,v,if_neg (by decide),duration] at d
  have t : Weave.time (program (route m)) false=37774*m := by omega
  have q := z.arrive
  have l := z.first.1
  rw [t,w,(Weave.read ..).1,v] at q
  rw [t,w,p,show phase false=2 from rfl] at l
  unfold Continues
  rw [show j-49104*↑m=j-↑(49104*m:Nat) by omega]
  refine ⟨?_,q⟩
  intro i e
  rw [l _ e,pair,show (2+1156*m+i)%34=(2+i)%34 by omega]
  rfl

/-- No cell outside this finite segment is required to regenerate
the next m leading edges. The original row is one such continuation. -/
theorem independent (x u : Word) (h : x.length=u.length) (k m : Nat) (y : Row)
    (a : ∀ i, ray k-49104*↑m≤i → i<ray k+34 →
      frame (native x u) (eta x u k) i=y i) : Continues y (ray k) m := by
  apply future
  · apply Scale.congruent (waiting x u h k m _ 0 rfl)
    intro i l r
    rw [(Drift.path false m).2.2.1] at l
    exact a i (by omega) (by omega)
  intro i l
  rw [←a _ (by omega) (by omega)]
  exact hot x u h k i l

def insert (y : Row) (j : Int) : Row := fun i =>
  if j≤i ∧ i<j+34 then (tip false).testBit (i-j).toNat else y i

theorem earlier_edge (x u : Word) (h : x.length=u.length) (k m t d : Nat)
    (a : t+34*d=eta x u k) :
    Continues (insert (frame (native x u) t) (ray k)) (ray k) m := by
  apply future
  · apply Scale.congruent (waiting x u h k m t d a)
    intro i _ r
    rw [insert,if_neg (by omega)]
  intro i l
  rw [insert,if_pos (by omega),show (ray k+↑i-ray k).toNat=i by omega]

/-- With the same next packets and bit, the leading-edge mechanism
preserves any relative delay exactly. -/
theorem lockstep {x y : Row} {t u : Nat} {j : Int} {s : Bool} {bs : List Block}
    (a : Hot (frame x t) j s bs) (b : Hot (frame y u) j s bs) :
    let r := j-↑(width bs)
    let d := Weave.time bs s
    pulse (frame x (t+d)) r (state bs s) ∧
    pulse (frame y (u+d)) r (state bs s) ∧
    (∀ i<d, frame x (t+i) r=frame y (u+i) r) := by
  refine ⟨by rw [Ruler.add];exact a.arrive,by rw [Ruler.add];exact b.arrive,?_⟩
  intro i h
  rw [Ruler.add,Ruler.add,a.first.1 _ h,b.first.1 _ h]

end Rule30.Grid.DelayWord.Order

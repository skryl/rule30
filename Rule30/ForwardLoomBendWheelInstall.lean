import Rule30.ForwardLoomBendWheelQueue
import Rule30.ForwardLoomBendWheelAlarm

/-! One distant switch starts the recurring receiver. Fixed geometry,
an initial older bit and an ultimately periodic stream of operations
give common periodic exteriors for both switch values. -/
namespace Rule30.ForwardLoom.Bend.Wheel
open HiddenTile
open HiddenTile.Willow (Slot pair)
open HiddenTile.Twig (Feed)
open HiddenTile.Birch (Exterior)
open Intake (setup)

def board (n : Nat) (q b : Bool) (f : Feed) := Intake.line n q b (supply f 0)

variable {f : Feed} {a p : Nat} {x : Row} {u : Nat} {i : Slot}

theorem Started.west (g : Started x u f i) (k : Nat) (j : Int) (l : j≤0) :
    run x (u+period*k) j=supply f k (j-16856) := by
  have h := (g.1.after k).base (j-16856) (by omega)
  rw [Ivy.machine,Fir.view,show (16856:Int)+(j-16856)=j by omega,Nat.zero_add] at h
  rw [run_add]
  exact h

theorem Started.exterior (g : Started x u f i) (r : Ivy.Repeats f a p) :
    ∃v d,0<d ∧ v+d≤2^(2*(u+period*a+period*p)) ∧ Exterior x v d := by
  have h : Birch.Returns x (u+period*a) (period*p) := by
    intro j l
    rw [show u+period*a+period*p=u+period*(a+p) by rw [Nat.mul_add,Nat.add_assoc],
      g.west _ _ l,g.west _ _ l,common r]
  exact h.exterior (Nat.mul_pos (by decide) r.1)

variable (n : Nat) (q : Bool) (f : Feed)

theorem launch (b : Bool) : Started (board n q b f) (setup n) f (pair q b) := by
  refine ⟨?_,Intake.approach n q b _⟩
  rw [Ready,Ivy.machine,board,Intake.line,Fir.view_run]
  have e (z : Row) : Fir.view (Fir.view z (-16876)) 16856=Fir.view z (-20) := by
    funext j
    rw [Fir.view,Fir.view,Fir.view,show (-16876:Int)+(16856+j)= -20+j by omega]
  rw [e]
  exact Intake.onboard n q b _

theorem one (j : Int) : board n q false f j≠board n q true f j ↔ j=16876+sender n+11 := by
  rw [board,board,Intake.line,Intake.line,Fir.view,Fir.view,Intake.switch]
  omega

theorem untouched (b : Bool) (j : Int) (h : j≠16876+sender n+11) :
    board n q false f j=board n q b f j := by
  cases b
  · rfl
  exact Classical.byContradiction (fun e => h ((one n q f j).mp e))

theorem east (b : Bool) (j : Int) (l : ↑(Intake.edge n)≤j) :
    board n q b f j=(tile false).testBit ((j-↑(Intake.edge n)).toNat%26) := by
  have h : (Intake.edge n:Int)=16876+sender n+26 := by unfold Intake.edge sender Phase.start;omega
  rw [←untouched _ _ _ _ _ (by omega),board,Intake.line,Fir.view,Intake.install,
    if_neg (by unfold inlet Phase.lip;omega)]
  change idle n _=_
  rw [shifted _ _ (by unfold inlet Phase.lip;omega),lane,
    show ((-16876+j-sender n)%26).toNat=(j-↑(Intake.edge n)).toNat%26 by omega]
  rfl

def code (v d : Nat) (l : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => board n q false f (-1-↑(v+i.val))),
    by rw [List.length_ofFn];exact l⟩
  right := ⟨List.ofFn (fun i : Fin 26 => (tile false).testBit i.val),
    by rw [List.length_ofFn];decide⟩
  start _ := -↑v
  data w := List.ofFn fun i : Fin (v+Intake.edge n) =>
    board n q (w.head?.getD false) f (-↑v+↑i.val)

theorem rows {v d : Nat} (l : 0<d) (h : Exterior (board n q false f) v d) (w : List Bool) :
    (code n q f v d l).row w=board n q (w.head?.getD false) f := by
  funext j
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    rw [h.read l,show (-1:Int)-↑(v+(-↑v-j-1).toNat)=j by omega]
    apply untouched
    unfold sender Phase.start;omega
  split
  · rw [show -(↑v:Int)+↑(j- -↑v).toNat=j by omega]
  simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [east _ _ _ _ _ (by omega),
    show (j- -↑v).toNat-(v+Intake.edge n)=(j-↑(Intake.edge n)).toNat by omega]

theorem periodic (r : Ivy.Repeats f a p) :
    ∃e : Encoding,∀w,e.row w=board n q (w.head?.getD false) f := by
  obtain ⟨v,d,l,_,h⟩ := (launch n q f false).exterior r
  exact ⟨code n q f v d l,rows n q f l h⟩

def fromWord (w : List Bool) (k : Nat) := w[k]?.getD false

theorem finite (w : List Bool) :
    ∃e : Encoding,∀b,
      let x := run (e.row [b]) (setup n)
      head x 0=q ∧ waiting x 0=b ∧
      (∀k,fresh x k=fromWord w k ∧ child x (k+2)=fromWord w k) ∧
      (∀k v,let z := run (write x k v) 11;
             run z 16075 1733=waiting x k ∧ child z 1=v) := by
  have r : Ivy.Repeats (push (stream (fromWord w))) w.length 1 := by
    refine ⟨by decide,fun k l => ?_⟩
    funext i
    simp [push,stream,fromWord,List.getElem?_eq_none l,
      List.getElem?_eq_none (show w.length≤k+1 by omega)]
  obtain ⟨e,h⟩ := periodic n q _ r
  refine ⟨e,fun b => ?_⟩
  rw [h]
  have a := (launch n q (push (stream (fromWord w))) b).1
  have h0 := a.stored 0
  rw [Twig.state,Willow.pair.left,Willow.pair.right] at h0
  exact ⟨h0.1,h0.2,fun k => by simpa only [Nat.zero_add] using independent a k,
    fun k v => (a.independent k v).2⟩

end Rule30.ForwardLoom.Bend.Wheel

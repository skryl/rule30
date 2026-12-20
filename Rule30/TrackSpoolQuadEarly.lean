import Rule30.TrackSpoolQuadWindow

/-! Before the nested selections, every X or Y script uses
literal pins at T−2. The single high of a zero record lies on
the mutable ray of that lane's tail. -/
namespace Rule30.TrackSpool.Quad
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Switch (text sample full select address data pick input phase)
set_option Elab.async false
set_option maxHeartbeats 1400000

def constant (y : Row) (s : Nat) (z : Int) (p : Bool) :=
  y (z+↑(s+4:Nat)+(if p then 1 else 2))
def unit (P : Word) (x : Row) (s : Nat) (z : Int) (p y : Bool) (u : Bool → Word) :=
  sample (wire x s z (radius P) false) (text P p y (u false)) ++
  sample (wire x s z (radius P) true) (text P p y (u true))
def read (P : Word) (x : Row) (s : Nat) (z : Int) (p y : Bool)
    (n : Nat) (whereAt : Nat → Nat) (u : Bool → Word) : Switch.Config P :=
  ⟨Weave.slot (constant x s z p),
    (List.ofFn fun i : Fin n => unit P x s (along (z-8) (radius P) (whereAt i)) p y u).flatten⟩
def before (P : Word) (x : Row) (s : Nat) (z : Int) (h t k : Nat) (y : Bool) :=
  read P x s z (decide (k=h+1)) y (Switch.width h t k)
    (fun i => address h t (2^k*i)) (fun b => [b])
def expanded (P : Word) (x : Row) (s : Nat) (z : Int) (t : Nat) (y : Bool) :=
  read P x s z (phase t) y (Switch.count t) id (Track.emit P)

variable {P w bs : Word} {h t k n j e s m : Nat} {z : Int} {x : Row} {b d : Bool} {q : Q}

theorem stable (g : Front.East x z) (e : Nat) (p : Bool) :
    constant (run x (date e+4)) (date e) z p=p := by
  have h := Cross.later e
  rw [constant,Window.downstream g _ _ (by split <;> omega),Pulse.travel,Pulse.base,date]
  cases p
  · rw [decide_eq_false (by simp;omega)]
  rw [decide_eq_true (by simp;omega)]

theorem recorded (g : Live x s z q (layer P d (radius P) m b)) (a : P≠[]) (p y : Bool)
    (u : Bool → Word) (l : ∀v,(u v).length≤P.length+1) :
    unit P (run x (s+4)) s z p y u=text P p y (u b) := by
  have r (c : Bool) :
      sample (wire (run x (s+4)) s z (radius P) c) (text P p y (u c))=
        if decide (b=c) then text P p y (u c) else [] := by
    apply measured a (Nat.le_trans (Switch.fit _ _ _ (l c)) (sized _))
    intro i h v
    exact early g (by unfold radius;omega) _ _
  rw [unit,r,r]
  cases b <;> simp

theorem seen (g : Installed x (date e) z P (radius P) h t w)
    (a : P≠[]) (f : Front.East x z) (p y : Bool) (whereAt : Nat → Nat)
    (u : Bool → Word) (l : ∀v,(u v).length≤P.length+1) (v : Fin n → Bool)
    (d : ∀i,(data h t w)[whereAt i.val]?=some (v i)) :
    read P (run x (date e+4)) (date e) z p y n whereAt u=
      Switch.config P p y ((List.ofFn v).flatMap u) := by
  rw [read,stable f,Switch.config]
  congr 1
  apply Switch.assemble
  intro i
  obtain ⟨_,_,r⟩ := element g (d i)
  exact recorded r a _ _ _ l

theorem plain (g : Installed x (date e) z P (radius P) h t w)
    (a : P≠[]) (f : Front.East x z) (l : w.length=full h t) (d : k≤h+1) (y : Bool) :
    before P (run x (date e+4)) (date e) z h t k y=
      Code.epoch (Switch.source P w) (2*k+y.toNat) := by
  have v := seen g a f (decide (k=h+1)) y (fun i => address h t (2^k*i))
    (fun b => [b]) (by simp) (fun i : Fin (Switch.width h t k) => input w (2^k*i))
    (fun i => Switch.literal w (Switch.addresses d i.isLt))
  rw [List.flatMap_singleton'] at v
  rw [Switch.epoch,Switch.early P l d];exact v

theorem substitution (g : Installed x (date e) z P (radius P) h t w)
    (a : P≠[]) (f : Front.East x z) (l : w.length=full h t) (y : Bool) :
    expanded P (run x (date e+4)) (date e) z t y=
      Code.epoch (Switch.source P w) (2*(h+2)+y.toNat) := by
  rw [Switch.epoch,Switch.expansion P l]
  apply seen g a f (phase t) y id (Track.emit P)
    (by intro v;cases v <;> simp [Track.emit])
    (fun i : Fin (Switch.count t) => input w (pick h i))
  intro i
  rw [data,id,List.getElem?_append_left (by rw [select,List.length_ofFn];exact i.isLt),
    select,List.getElem?_ofFn,dif_pos i.isLt]

end Rule30.TrackSpool.Quad

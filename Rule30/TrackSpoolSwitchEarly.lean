import Rule30.TrackSpoolSwitchWindow

/-! Direct X and Y records for every initial thinning and the
first variable-length substitution. The board addresses are
fixed by the input length. Reading the low and high alternatives
and dropping vacant slots suffices, including for long P. -/
namespace Rule30.TrackSpool.Switch
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 2000000

def wire (P : Word) (x : Row) (s : Nat) (z : Int) (j : Nat) (b : Bool) (k : Nat) (v : Bool) :=
  if v then (if b then pin x s z (radius P) j k true else control x s z (radius P) j)
  else constant x s z (2*(capacity P*j+k)+1+b.toNat) false
def unit (P : Word) (x : Row) (s : Nat) (z : Int) (j : Nat) (p y : Bool) (u : Bool → Word) :=
  sample (wire P x s z j false) (text P p y (u false)) ++
  sample (wire P x s z j true) (text P p y (u true))
def read (P : Word) (x : Row) (s : Nat) (z : Int) (p y : Bool)
    (n : Nat) (whereAt : Nat → Nat) (u : Bool → Word) : Config P :=
  ⟨Weave.slot (constant x s z 0 p),
    (List.ofFn fun i : Fin n => unit P x s z (whereAt i) p y u).flatten⟩
def before (P : Word) (x : Row) (s : Nat) (z : Int) (h t k : Nat) (y : Bool) :=
  read P x s z (decide (k=h+1)) y (width h t k)
    (fun i => address h t (2^k*i)+1) (fun b => [b])
def expanded (P : Word) (x : Row) (s : Nat) (z : Int) (t : Nat) (y : Bool) :=
  read P x s z (phase t) y (count t) (fun i => i+1) (Track.emit P)

variable {P w bs : Word} {h t k n j e : Nat} {z : Int} {x : Row} {b : Bool}

theorem recordedUnit (g : Cross.Live x (Cross.time e) z true (radius P) bs)
    (a : P≠[]) (f : Front.East x z) (l : bs[j]?=some b) (p y : Bool)
    (u : Bool → Word) (m : ∀v,(u v).length≤P.length+1) :
    unit P (run x (Cross.time e+1)) (Cross.time e) z j p y u=text P p y (u b) := by
  have r (c : Bool) :
      sample (wire P (run x (Cross.time e+1)) (Cross.time e) z j c) (text P p y (u c))=
        if decide (b=c) then text P p y (u c) else [] := by
    apply recorded a (fit _ _ _ (m c))
    intro i w v
    cases v
    · rw [wire,if_neg Bool.false_ne_true,stable f];rfl
    rw [wire,if_pos rfl,mark g l (by unfold radius;omega)];rfl
  rw [unit,r,r]
  cases b <;> simp

theorem assemble (P : Word) (p y : Bool) (u : Bool → Word)
    (f : Fin n → Word) (v : Fin n → Bool)
    (l : ∀i,f i=text P p y (u (v i))) :
    (List.ofFn f).flatten=text P p y ((List.ofFn v).flatMap u) := by
  induction n with
  | zero => rw [List.ofFn_zero,List.ofFn_zero,List.flatMap_nil,empty];rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,List.flatMap_cons,join,l]
    exact congrArg (_++·) (ih _ _ (fun i => l i.succ))

theorem seen (g : Cross.Live x (Cross.time e) z true (radius P) bs)
    (a : P≠[]) (f : Front.East x z) (p y : Bool) (whereAt : Nat → Nat)
    (u : Bool → Word) (m : ∀v,(u v).length≤P.length+1) (v : Fin n → Bool)
    (l : ∀i,bs[whereAt i.val]?=some (v i)) :
    read P (run x (Cross.time e+1)) (Cross.time e) z p y n whereAt u=
      config P p y ((List.ofFn v).flatMap u) := by
  rw [read,stable f,config]
  congr 1
  exact assemble _ _ _ _ _ _ (fun i => recordedUnit g a f (l i) p y u m)

theorem plain (g : Cross.Live x (Cross.time e) z true (radius P) (laneBits h t w))
    (a : P≠[]) (f : Front.East x z) (l : w.length=full h t) (d : k≤h+1) (y : Bool) :
    before P (run x (Cross.time e+1)) (Cross.time e) z h t k y=Code.epoch (source P w) (2*k+y.toNat) := by
  have v := seen g a f (decide (k=h+1)) y (fun i => address h t (2^k*i)+1)
    (fun b => [b]) (by simp) (fun i : Fin (width h t k) => input w (2^k*i))
    (fun i => literal w (addresses d i.isLt))
  rw [List.flatMap_singleton'] at v
  rw [epoch,early P l d];exact v

theorem substitution (g : Cross.Live x (Cross.time e) z true (radius P) (laneBits h t w))
    (a : P≠[]) (f : Front.East x z) (l : w.length=full h t) (y : Bool) :
    expanded P (run x (Cross.time e+1)) (Cross.time e) z t y=
      Code.epoch (source P w) (2*(h+2)+y.toNat) := by
  rw [epoch,expansion P l]
  apply seen g a f (phase t) y (fun i => i+1) (Track.emit P)
    (by intro v;cases v <;> simp [Track.emit]) (fun i : Fin (count t) => input w (pick h i))
  intro i
  rw [laneBits,List.getElem?_cons_succ,data,List.getElem?_append_left
    (by rw [select,List.length_ofFn];exact i.isLt),select,List.getElem?_ofFn,dif_pos i.isLt]

end Rule30.TrackSpool.Switch

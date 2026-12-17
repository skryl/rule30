import Rule30.TrackPairReadSingleKey

/-! Quiet coasts and the immutable bit at moving site −1, two
ticks before every strobe. The latter applies to all inputs,
including failed trials. -/
namespace Rule30.TrackPairRead.Single
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackFlag.Walk (date valid edge cover snapshot)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program} {e t u v n : Nat} {w : Word} {x : Row} {r : Int}

def Begins (p : CTS.Program) :=
  (panel p).e.seed 1=false ∧ (panel p).e.seed 2=true

theorem begins (h : TrackFlag.Glide.Starts p) : Begins p :=
  ⟨TrackFlag.Glide.lead h 0 (by decide),TrackFlag.Glide.lead h 1 (by decide)⟩

theorem spread (a : ∀j,j≤n → path p (t+j)=r+↑(t+j))
    (b : ∀j,j≤n → view p x (t+j)=false) :
    ∀i,r≤i → i≤r+2*↑n → frame x t i=false := by
  have z (j : Nat) (g : j≤n) : frame x (t+j) r=false := (atRay (a j g) x).symm.trans (b j g)
  clear a b
  induction n generalizing t with
  | zero => exact fun i l h => by rw [show i=r by omega];exact z 0 (by omega)
  | succ n ih =>
    have k := ih (t:=t+1) (fun j l => by rw [show t+1+j=t+(j+1) by omega];exact z _ (by omega))
    intro i l h
    apply cover (x:=x) (t:=t) (r:=r) (2*n) (z 0 (by omega)) _ i l (by omega)
    exact fun p a b => k p a (by omega)

theorem expires (h : u≤finish p e+22) (q : ∀t,u<t → t<v →
    view p ((Queue.code p).row w) t=false) : v+2<edge p (e+1) := by
  let f := finish p e+23
  let n := depth p (e+1)+TrackFlag.Glide.Raw.gap p+4
  have a := room p e
  have b : f+n+2<edge p (e+1) := by unfold f n;omega
  have d : finish p e+21≤f ∧ u<f := by unfold f;omega
  by_cases g : v+2<edge p (e+1)
  · exact g
  have y := spread (t:=f) (n:=n) (p:=p)
    (fun j l => coast (e:=e) (by omega) (by omega)) (fun j l => q _ (by omega) (by omega))
  have z := y (Queue.stop p) (by unfold ray Queue.stop;omega)
    (by unfold ray n TrackFlag.Glide.Raw.gap Queue.stop;omega)
  have bright : frame ((Queue.code p).row w) f (Queue.stop p)=true :=
    Four.edge p w true f
  exact False.elim (Bool.false_ne_true (z.symm.trans bright))

theorem prior (p : CTS.Program) (w : Word) (e : Nat) :
    ∀i,(-1:Int)≤i → frame ((Queue.code p).row w) (date p e-1) i=(panel p).e.seed i := by
  have y := room p e
  apply TrackFlag.Walk.previous (k:=Queue.stop p)
  · rw [Nat.sub_add_cancel (by omega : 1≤date p e),snapshot]
    intro i l
    have z : (panel p).source=(-2:Int) := rfl
    have d : (panel p).tap 0<i := by have := (panel p).geometry 0;omega
    have b := (panel p).periodic 0 0 (TrackFlag.Walk.index p w e) i d
    rw [Nat.pow_zero,Nat.one_mul,Nat.zero_add,(panel p).fromSeed 0,Nat.mul_zero,
      Nat.zero_add] at b
    exact b
  intro i l
  rw [Queue.encoded,show (panel p).e.seed i=false from HeadSplit.above _ _ _ l]
  exact (Pulse.dark (j:=Queue.stop p) (fun k h => Queue.outside p w k (.inr h)) _).2 i l

theorem one (g : Begins p) (w : Word) (e : Nat) :
    frame ((Queue.code p).row w) (date p e-2) (-1)=true := by
  let t := date p e-2
  let y := (Queue.code p).row w
  have z : t+1=date p e-1 := by have := room p e;unfold t;omega
  have a : frame y (t+1) (-1)=false := by
    rw [z,prior _ _ _ _ (by decide),TrackFlag.Walk.west _ _ (by decide)]
  have b : frame y (t+1) 0=true := by
    rw [z,prior _ _ _ _ (by decide),TrackFlag.Walk.origin]
  have c : frame y (t+1) 1=false := by
    rw [z,prior _ _ _ _ (by decide)]
    exact g.1
  change frame y t (-1)=true
  cases h : frame y t (-1)
  · have q := cover 0 h (fun j _ _ => by rw [show j= -1 by omega];exact a)
    rw [TrackFlag.Walk.update,q _ (by omega) (by omega),q _ (by omega) (by omega)] at b
    have k : frame y t 2=true := by simpa [localRule] using b
    rw [TrackFlag.Walk.update,q 1 (by omega) (by omega),show (1:Int)+1=2 by decide,k] at c
    contradiction
  rfl

end Rule30.TrackPairRead.Single

import Rule30.WatchHeadRearmInstall
import Rule30.WatchHeadSirenPath

/-!
A literal Queue upper suffix is preserved. Every genuine Queue
command interval contains a qualified sample. The sample reads the
actual eastern field, without identifying it with a Queue mark.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
open Pulse (Word)
open CTS (Program)
open Watched.Control (Code)

def input (p : Program) (w : Word) (k n u : Nat) :=
  u%2^n+2^n*Station.suffix p w ((panel p).tap k)

def offset (p : Program) (k n : Nat) : Int := 10+↑n-(panel p).tap k

def mount (d : Option Nat) (p : Program) (w : Word) (k n u : Nat) : Mount p w where
  x := install d (input p w k n u)
  d := offset p k n
  b := -↑(width d)-offset p k n
  k := k
  tail := by
    intro i
    rw [reference,show offset p k n+(-↑(width d)-offset p k n-↑i)= -↑(i+width d:Nat)
      by omega,tail]
  cover := by
    intro i l
    obtain ⟨a,rfl⟩ : ∃ a : Nat, i=(panel p).tap k+↑a :=
      ⟨(i-(panel p).tap k).toNat,by omega⟩
    rw [show offset p k n+((panel p).tap k+↑a)=10+↑(n+a:Nat) by unfold offset;omega,
      suffix,input,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos n)),
      if_neg (by omega),Nat.add_sub_cancel_left,Station.unpack,Queue.encoded]

def encoding (d : Code (Option Nat)) (p : Program) (k n u : Code Nat) :=
  code d (fun w => input p w (k w) (n w) (u w))

theorem row (d : Code (Option Nat)) (p : Program) (k n u : Code Nat) (w : Word) :
    (encoding d p k n u).row w=(mount (d w) p w (k w) (n w) (u w)).x := by
  rw [encoding,placed]
  rfl

def slot (t : Nat) := (t+3)/20
def whenReady (t : Nat) := 20*slot t+16

theorem every (t : Nat) : t≤whenReady t ∧ whenReady t<t+20 := by
  unfold whenReady slot
  omega

theorem inside {p : Program} {w : Word} {i v a : Nat} (m : Mount p w)
    (visit : m.Visit i v) (move : m.move v a) :
    (panel p).P*v≤whenReady ((panel p).P*v) ∧
    whenReady ((panel p).P*v)<(panel p).P*(v+a) := by
  have pos := ((m.steps _ _ (m.actual visit).2).2 _ move).1
  have b : 32≤(panel p).P := by
    rw [power]
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 5≤bits p by unfold bits;omega)
  have c := Nat.le_mul_of_pos_right (panel p).P pos
  rw [Nat.mul_add]
  have h := every ((panel p).P*v)
  omega

theorem candidate (p : Program) (w : Word) (k n u i : Nat)
    (live : (Siren.after (CTS.initial p w) i).tape≠[]) :
    let m := mount none p w k n u
    ∃ v a, m.Visit i v ∧ m.move v a ∧
      (panel p).P*v≤whenReady ((panel p).P*v) ∧
      whenReady ((panel p).P*v)<(panel p).P*(v+a) ∧
      Armed (run m.x (20*slot ((panel p).P*v))) always ∧
      (detector.fires (run m.x (whenReady ((panel p).P*v))) ↔
        run m.x (whenReady ((panel p).P*v)) 9=true) := by
  intro m
  obtain ⟨v,hv⟩ := m.existsAt i live
  obtain ⟨a,ha⟩ := (m.steps _ _ (m.actual hv).2).1.mpr live
  obtain ⟨lo,hi⟩ := inside m hv ha
  have e : Armed m.x always := installed none _
  refine ⟨v,a,hv,ha,lo,hi,e.rearm _,?_⟩
  rw [e.continuous,and_iff_right (by unfold whenReady;omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm

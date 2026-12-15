import Rule30.TwoRenewChainTime

/-!
A general stationary receiver for a computation described by an
elapsed time and a displacement. It applies both before and after
an edit in the right half of the receiver's original cone.
-/
namespace Rule30.Two.Renewal.Sign.Chain.Station
open Feedback Feedback.Five
open Routing.Op (LeftEq)
open Query (adapter)

def arm (t : Nat) := Receiver.arm t adapter
def date (t : Nat) := Receiver.date t adapter
def size (t : Nat) :=
  Handoff.span (Receiver.rounds t) adapter+Handoff.delay (Receiver.rounds t) adapter
def anchor (t : Nat) (d : Int) := Receiver.site t+d
def origin (t : Nat) (d : Int) : Int := 6*(size t:Int)+anchor t d
def seed (x : Row) (t : Nat) (d : Int) := shift x (anchor t d)
def board (x : Row) (t : Nat) (d : Int) := Receiver.board t adapter (seed x t d)
def edited (x : Row) (t : Nat) (d : Int) (u : Nat) (p : Int) :=
  cut (board x t d) u (origin t d+p)

theorem translate (x : Row) (t : Nat) (d : Int) : board x t d=shift x (origin t d) := by
  funext i
  change x (i-6*(size t:Int)-anchor t d)=x (i-origin t d)
  rw [origin,show i-6*(size t:Int)-anchor t d=i-(6*size t+anchor t d) by omega]

theorem relative (x : Row) (t : Nat) (d : Int) (u : Nat) (p : Int) :
    edited x t d u p=shift (cut x u p) (origin t d) := by
  rw [edited,translate,toggle_shift]

theorem aligned (x : Row) (t : Nat) (d : Int) (u : Nat) :
    Receiver.focus t (run (seed x t d) u)=arrive x u d := by
  funext j
  unfold Receiver.focus seed shift arrive
  rw [Recurrent.translate,anchor,show j+Receiver.site t-(Receiver.site t+d)=j-d by omega]

variable {x : Row} {t u : Nat} {d p : Int}

theorem ready (h : LeftEq (arrive x t d) (arm t)) :
    Receiver.Ready (run (seed x t d) t) t adapter := by
  rw [Receiver.Ready,aligned]
  exact h

theorem alarm (h : LeftEq (arrive x t d) (arm t)) (n : Nat) :
    detector.fires (run (board x t d) n) ↔ n=date t ∧ arrive x t d 0=true := by
  have g := congrFun (aligned x t d t) 0
  rw [Receiver.focus,Int.zero_add] at g
  rw [board,Receiver.pulse (ready h),Query.accepts,g]
  rfl

theorem resumed (h : LeftEq (arrive x t d) (arm t)) (l : u≤t)
    (b : -(u:Int)≤anchor t d+p) (e : LeftEq (arrive (cut x u p) (t-u) d) (arm t))
    (n : Nat) : detector.fires (run (edited x t d u p) n) ↔
      u+n=date t ∧ arrive (cut x u p) (t-u) d 0=true := by
  let v := seed (cut x u p) t d
  have r : Receiver.Ready (run v (t-u)) t adapter := by
    rw [Receiver.Ready,show v=seed _ _ _ from rfl,aligned]
    exact e
  have a : ∀ j< -(u:Int), v j=run (seed x t d) u j := by
    intro j g
    have z : v=cut (seed x t d) u (anchor t d+p) := (toggle_shift x u p _).symm
    rw [z,cut,Recurrent.toggle,if_neg (by omega)]
  have m : t≤13*Receiver.rounds t := by unfold Receiver.rounds Receiver.chunks;omega
  have f := Receiver.transfer r
  have z : Handoff.arrival (Receiver.rounds t) t (run v (t-u))=
      Handoff.arrival (Receiver.rounds t) u v := by
    funext i
    rw [Handoff.arrival,Handoff.arrival,←run_add,
      show t-u+(13*Receiver.rounds t-t)=13*Receiver.rounds t-u by omega]
  rw [z] at f
  have c : edited x t d u p=board (cut x u p) t d := by rw [translate,relative]
  have g := congrFun (aligned (cut x u p) t d (t-u)) 0
  rw [Receiver.focus,Int.zero_add] at g
  rw [c,board,Receiver.board,Handoff.resumed (Handoff.guarded (Receiver.live (ready h)))
    (Nat.le_trans l m) a f n,Query.accepts]
  change u+n=date t ∧ run v (t-u) (Receiver.site t)=true ↔ _
  rw [show run v (t-u) (Receiver.site t)=_ from g]

def install (x : Row) (t : Nat) (d : Int) : Encoding :=
  Feedback.patch Parity.period (fun _ => -66*(size t:Int))
    (fun _ => 72*size t+(anchor t d).toNat+8) (fun _ => board x t d)

theorem built (h : LeftEq (arrive x t d) (arm t)) (b : ∀ j, 8≤j → x j=false) :
    (install x t d).row []=board x t d := by
  apply Feedback.patched
  · intro i u
    change i< -66*(size t:Int) at u
    let j := (-66*(size t:Int)-i-1).toNat
    have a : Parity.period.read j=decide (j%2=0) := by
      have v : ∀ r : Fin Parity.period.bits.length,
          Parity.period.bits.get r=decide (r.val=0) := by decide
      exact v ⟨_,Nat.mod_lt j Parity.period.positive⟩
    have v := Handoff.exterior (Receiver.live (ready h))
    change Pad.Fixed (seed x t d) (size t) at v
    change Parity.period.read j=seed x t d (i-6*(size t:Int))
    rw [a,v _ (by omega),Wall.stripe]
    unfold j
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  intro i u
  change -66*(size t:Int)+↑(72*size t+(anchor t d).toNat+8:Nat)≤i at u
  rw [translate,shift,b _ (by unfold origin;omega)]

end Rule30.Two.Renewal.Sign.Chain.Station

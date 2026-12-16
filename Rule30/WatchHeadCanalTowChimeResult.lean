import Rule30.WatchHeadCanalTowChimeRead

/-! One-column stationary detection of the first post-pop
exhaustion, plus the same result under either contact replacement. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
namespace Chime
open Quick.Seven.Library
open Compass.Pulse (Word)
set_option maxRecDepth 9000

theorem test {x : Row} {t n : Nat} {a b : Bool}
    (g : Packet.Has (run x t) (port t n) 12 (pins a b)) (c d : Bool) :
    Verdict (fun s => history t n x c d s 0) t n c d := by
  apply verdict (y:=history t n x c d)
  · rw [history,if_neg (by omega),Nat.sub_self,run]
    exact (ready _ _ _ g).substitute _ _
  · intro u l
    rw [history,if_pos l,beat,show 25*↑u=(0:Int)+25*↑u by omega,←Steer.run_wall]
    have e := (length t n).2.1
    exact light_cone (fun i _ _ => lower t n x i (by omega))
  intro r
  rw [history,history,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left,
    Nat.sub_self,run]

variable (n : Nat) (u : Word)

def trace (s : Nat) := run (board n u) s 0

theorem answer :
    Verdict (trace n u) 768 n (u.head?==some false) u.head?.isSome := by
  have v := test (pinsAt n u) (u.head?==some false) u.head?.isSome
  simp only [ordinary (pinsAt n u)] at v
  exact v

theorem timing :
    window 768 n=121071+8905*n ∧ 768+delay 768 n=121082+8905*n := by
  rw [window,delay,show hops 768 n=1849+137*n by rfl]
  omega

theorem empty :
    (∃s,trip (trace n u) s) ↔ Unison.tape u 1=[] := by
  rw [detect (answer n u),Harbor.empty]
  rcases u.head? with (_|(_|_)) <;> decide

theorem physical :
    let c := clock n u
    (∃s,trip (trace n u) s) ↔ c.row 3 (c.tap 4)=false ∧ c.row 3 (c.tap 5)=false := by
  dsimp only
  exact ((empty n u).trans ((Tow.alarm n u).trans (stops n u)).symm).trans (Tow.physical n u)

theorem live (h : u≠[]) : trace n u=beat := by
  have q := answer n u
  cases u with
  | nil => contradiction
  | cons b u => cases b <;> exact q

theorem first :
    let f := trace n []
    (∀r<121082+8905*n,f r=beat r) ∧
    f (121082+8905*n)=true ∧ beat (121082+8905*n)=false ∧
    trip f (121071+8905*n) ∧ ∀s<121071+8905*n,¬trip f s := by
  dsimp only
  rw [←(timing n).1,←(timing n).2]
  exact answer n []

theorem restricted (m : Nat) :
    (∃s,trip (trace n (List.replicate m true)) s) ↔
      ∃k,Unison.tape (List.replicate m true) k=[] := by
  rw [empty,←Harbor.restricted,Harbor.alarm,Harbor.stops]

end Chime
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow

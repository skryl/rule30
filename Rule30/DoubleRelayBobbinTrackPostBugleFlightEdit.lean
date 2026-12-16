import Rule30.DoubleRelayBobbinTrackPostBugleFlightEncoding

/-! A one-cell edit at delivery starts or suppresses every report.
Slide the original detector over the whole spliced column, including
all windows straddling the edit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Flight
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)
open Beacon (found)

def listen (dense : Bool) (f : Nat → Bool) (t : Nat) :=
  f t=true ∧ f (t+64360)=true ∧ f (t+64361)=true ∧ Seen dense f (t+191329)

variable {x : Row} {k t : Nat} {a b : Bool}

theorem ordinary (dense : Bool) (x : Row) (t : Nat) :
    listen dense (fun s => run x s (-884)) t ↔ report dense x t := by
  unfold report marker
  simp only [and_assoc]
  rfl

theorem after (g : Launch x k a b) (l : 0<k) (dense : Bool) (t : Nat) :
    listen dense (edited x (64360*k)) t ↔
      (a && b)=false ∧ ∃n,t=64360*k+138628*n+482 := by
  have h := toggle (receipt g l)
  constructor
  · rintro ⟨p,q,r,u⟩
    have z : 64360*k<t+138146 := by
      apply Nat.lt_of_not_ge
      intro e
      rw [Bugle.far x (by omega)] at p
      rw [Bugle.far x (by omega)] at q
      rw [Bugle.far x (by omega)] at r
      exact tooEarly g e ⟨p,q,r⟩
    rw [onward _ _ (by omega),tone h] at u
    obtain ⟨f,n,e⟩ := u
    cases n with
    | zero => omega
    | succ n => exact ⟨by cases a <;> cases b <;> simp_all,n,by omega⟩
  rintro ⟨f,n,rfl⟩
  have y := recurring h n
  have e (s : Nat) :
      edited x (64360*k) (64360*k+138628*n+482+s)=
        run (change (run x (64360*k))) (138628*n+482+s) (-884) := by
    rw [edited,if_neg (by omega),
      show 64360*k+138628*n+482+s-64360*k=138628*n+482+s by omega]
  refine ⟨?_,(e 64360).trans y.2.1,(e 64361).trans y.2.2,?_⟩
  · exact (e 0).trans y.1
  rw [onward _ _ (by omega),tone h]
  exact ⟨by simp [f],n+1,by omega⟩

theorem intervention (g : Launch x k a b) (l : 0<k) (dense : Bool) :
    let T := 64360*k
    run x T 164=(a && b) ∧
    (∀j,run x T j≠change (run x T) j ↔ j=164) ∧
    ∀t,(listen dense (fun s => run x s (-884)) t ↔
        (a && b)=true ∧ ∃n,t=T+138628*n+482) ∧
      (listen dense (edited x T) t ↔
        (a && b)=false ∧ ∃n,t=T+138628*n+482) := by
  intro T
  exact ⟨site (receipt g l),Bugle.only _,fun t =>
    ⟨(ordinary _ _ _).trans (located g l _ _),after g l _ _⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Flight

import Rule30.DoubleRelayBobbinTrackPostBugleStockInput

/-! A one-cell edit on any generated gate reverses every subsequent
report decision. The command program and its quiet tail stay intact. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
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
open Flight (marker report)

def flip (m n : Nat) (v : Bool) := if m≤n then !v else v

variable {x : Row} {s : List Bool} {v : Bool} {c m n : Nat}

theorem complement (s : List Bool) (v : Bool) (n : Nat) :
    accum s (!v) n= !(accum s v n) := by
  induction n generalizing s v with
  | zero => rfl
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      have e : update b (!v)= !(update b v) := by cases b <;> cases v <;> rfl
      change accum s (update b (!v)) n= !(accum s (update b v) n)
      rw [e,ih]

theorem column (x : Row) (a b t : Nat) :
    edited x (a+b) (a+t)=edited (run x a) b t := by
  rw [edited,edited,run_add,run_add]
  simp [Nat.add_sub_add_left]

theorem portion (dense : Bool) (x : Row) (a b t : Nat) :
    Seen dense (edited x (a+b)) (a+t) ↔ Seen dense (edited (run x a) b) t := by
  simp only [Seen,Nat.add_assoc,column]

theorem switched (g : gate x (script c s) v) (l : c≤100) (r : m≤s.length) (dense : Bool)
    (t : Nat) :
    Seen dense (edited x (138628*m)) t ↔
      ∃n<s.length,flip m n (accum s v n)=true ∧ t=138628*n+53183 := by
  induction m generalizing x s v t with
  | zero =>
    rw [Nat.mul_zero,onward _ _ (Nat.zero_le _),Nat.sub_zero]
    change found true dense (change x) t ↔ _
    rw [detected (toggle g) l]
    simp only [complement,flip,Nat.zero_le,if_true]
  | succ m ih =>
    cases s with
    | nil => simp at r
    | cons b s =>
      by_cases u : t<138628
      · have h := beginBlank (reached g r) l
        rw [crossed h dense (by omega),firstTurn g l dense u]
        constructor
        · rintro ⟨q,rfl⟩
          exact ⟨0,by simp,by simp [flip,accum,q],rfl⟩
        rintro ⟨n,_,a,e⟩
        have : n=0 := by omega
        subst n
        simp [flip,accum] at a
        exact ⟨a,by omega⟩
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 138628≤t by omega)
      rw [Nat.mul_succ,Nat.add_comm (138628*m) 138628,portion,ih (step g) (by simpa using r)]
      constructor
      · rintro ⟨n,p,a,h⟩
        refine ⟨n+1,by simpa using p,?_,by omega⟩
        simp only [flip,Nat.succ_le_succ_iff]
        exact a
      rintro ⟨n,p,a,h⟩
      cases n with
      | zero => omega
      | succ n =>
        simp only [flip,Nat.succ_le_succ_iff] at a
        exact ⟨n,by simpa using p,a,by omega⟩

def Triple (f : Nat → Bool) (t : Nat) := f t=true ∧ f (t+64360)=true ∧ f (t+64361)=true

theorem stamped (g : gate x (script c s) v) (r : m≤s.length) (u : n<s.length) :
    Triple (edited x (138628*m)) (138628*n+482) := by
  by_cases a : n<m
  · rw [Triple,Bugle.far x (by omega),Bugle.far x (by omega),Bugle.far x (by omega)]
    exact mark g u
  have z := mark (toggle (reached g r)) (n:=n-m) (by rw [List.length_drop];omega)
  have h (j : Nat) :
      edited x (138628*m) (138628*n+482+j)=
        run (change (run x (138628*m))) (138628*(n-m)+482+j) (-884) := by
    rw [edited,if_neg (by omega),show 138628*n+482+j-138628*m=138628*(n-m)+482+j by omega]
  exact ⟨(h 0).trans z.1,(h 64360).trans z.2.1,(h 64361).trans z.2.2⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock

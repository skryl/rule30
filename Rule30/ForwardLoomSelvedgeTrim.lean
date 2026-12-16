import Rule30.ForwardLoomSelvedgeCompare

/-! A finite overlap test for shortening the initial patch.
Starting at the lower end of a known input segment, twice the
release time worth of agreement with the common background
suffices. No orbit search beyond that segment is needed. -/
namespace Rule30.ForwardLoom.Selvedge
open HiddenTile.Holly (Phase)
open HiddenTile.Holly.Home.Nine
open HiddenTile.Fir (view view_run)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (cancel)
open Rotor.Front.Pair.Compass (stock bit)
open Ruler (frame)

variable {x : Row} {f : Feed} {i : Phase} {n : Nat} {b : Int}

theorem steady (j : Int) (t : Nat) : right background t j=stock t (j+16) := by
  rw [show background=view (stock 0) 16 by funext u;rw [background,view,Int.add_comm u],right]
  rw [view_run,view,show (16:Int)+(j+↑t)=j+16+↑t by omega,
    ←show frame (stock 0) t (j+16)=run (stock 0) t (j+16+↑t) by rfl,
    Rotor.Front.Pair.Compass.DoubleTape.phase,Nat.zero_add]

theorem Ready.shared (g : Ready x f i n) (j : Int) (l : j+↑(endTime n)< -802) :
    right x (endTime n) j=right background (endTime n) j := by
  rw [steady,right,g.phase _ l,stock,stock]
  have a := (padding n).2.2
  apply bit.same
  unfold endTime period duration shift
  omega

theorem Ready.trim (g : Ready x f i n) (l : b+↑(endTime n)≤ -802)
    (h : ∀j,b≤j → j<b+2*↑(endTime n) → x j=background j)
    (j : Int) (u : j<b+2*↑(endTime n)) : x j=background j := by
  by_cases q : b≤j
  · exact h j q u
  have z (k : Nat) : x (b-1-k)=background (b-1-k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      apply cancel _ (g.shared _ (by omega))
      intro r a d
      by_cases v : r≤k
      · rw [show b-1-↑k+↑r=b-1-↑(k-r:Nat) by omega]
        exact ih _ (by omega)
      exact h _ (by omega) (by omega)
  have a := z (b-1-j).toNat
  rwa [show b-1-↑(b-1-j).toNat=j by omega] at a

theorem same (f h : Feed) (m : Nat) (e : ∀k,k<m → f k=h k) (c : Nat) (k r : Nat)
    (l : k+r=count m) :
    roll (quiet f m) c k r=roll (quiet h m) c k r := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    have p : quiet f m k=quiet h m k := by
      by_cases b : k<m
      · rw [quiet,quiet,if_pos b,if_pos b,e k b]
      rw [quiet,quiet,if_neg b,if_neg b]
    rw [roll,roll,p,ih (k+1) (by omega)]

theorem finite (f h : Feed) (m : Nat) (e : ∀k,k<m → f k=h k) (i : Phase) :
    board f i m=board h i m := by rw [board,board,same f h m e _ _ _ (by omega)]

end Rule30.ForwardLoom.Selvedge

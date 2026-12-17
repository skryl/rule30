import Rule30.TrackFlagDuoLens

/-! A winning trial announces itself by a single definitely stopped
view. Six adjacent ones two steps after the unknown old row are
enough. Two bits at each of two boundaries cover all cases. -/
namespace Rule30.TrackFlag.Walk.Duo
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Pulse (Word)
open Glide (Starts)
set_option Elab.async false
set_option maxHeartbeats 1900000

theorem table2 (b6 b7 a8 a9 : Bool) :
    let b5 := localRule true b6 b7
    let b4 := localRule true b5 b6
    let b3 := localRule true b4 b5
    let b2 := localRule true b3 b4
    let b1 := localRule true b2 b3
    let b0 := localRule true b1 b2
    let a7 := localRule b7 a8 a9
    let a6 := localRule b6 a7 a8
    let a5 := localRule b5 a6 a7
    let a4 := localRule b4 a5 a6
    let a3 := localRule b3 a4 a5
    let a2 := localRule b2 a3 a4
    let a1 := localRule b1 a2 a3
    stopped (a1,a2) (b0,b1)=true := by
  decide +revert +kernel

theorem readBack {a b u v x y i j : Bool}
    (p : a=x) (q : b=y) (s : u=i) (t : v=j)
    (h : stopped (x,y) (i,j)=true) : stopped (a,b) (u,v)=true := by
  rwa [p,q,s,t]

theorem cone2 (x : Row) (t : Nat) (r : Int)
    (h : ∀j : Nat,j<6 → bit x t r 2 j=true) :
    stopped (bit x t r 0 1,bit x t r 0 2) (bit x t r 1 0,bit x t r 1 1)=true := by
  have b5 := combine x t r 1 5 (h 5 (by decide)) rfl rfl
  have b4 := combine x t r 1 4 (h 4 (by decide)) b5 rfl
  have b3 := combine x t r 1 3 (h 3 (by decide)) b4 b5
  have b2 := combine x t r 1 2 (h 2 (by decide)) b3 b4
  have b1 := combine x t r 1 1 (h 1 (by decide)) b2 b3
  have b0 := combine x t r 1 0 (h 0 (by decide)) b1 b2
  have a7 := combine x t r 0 7 rfl rfl rfl
  have a6 := combine x t r 0 6 rfl a7 rfl
  have a5 := combine x t r 0 5 b5 a6 a7
  have a4 := combine x t r 0 4 b4 a5 a6
  have a3 := combine x t r 0 3 b3 a4 a5
  have a2 := combine x t r 0 2 b2 a3 a4
  have a1 := combine x t r 0 1 b1 a2 a3
  apply readBack a1 a2 b0 b1
  exact table2
    (bit x t r 1 6) (bit x t r 1 7)
    (bit x t r 0 8) (bit x t r 0 9)

variable {p : CTS.Program} {t e : Nat} {x : Row} {w : Word} {r : Int}

theorem incoming (g : 0<t) (h : path p t=r+↑t) (v : velocity p t=0) :
    tag (view p x) t=stopped (bit x (t-1) r 0 1,bit x (t-1) r 0 2)
      (bit x (t-1) r 1 0,bit x (t-1) r 1 1) := by
  unfold velocity at v
  cases t with
  | zero => omega
  | succ t =>
    rw [Nat.add_sub_cancel] at v
    simp only [tag,view,bit,frame,Nat.add_zero,Nat.add_sub_cancel]
    congr 3 <;> omega

theorem unlock (a : Starts p) (g : valid p e) (h : wins p w e) :
    key (view p ((Queue.code p).row w)) (date p e)=true := by
  have y := age p e
  have f := through g (Nat.le_refl _) (by unfold finish;omega)
  rw [key,incoming (by omega) f (opening g)]
  apply cone2
  intro j l
  rw [bit,show date p e-3-1+2=date p e-2 by omega]
  apply filled a g h _ (by omega)
  unfold ray depth duration
  omega

theorem licensed (h : key (view p x) t=true) :
    ∃e,(valid p e ∧ t=date p e) ∨ (finish p e+4≤t ∧ t≤finish p e+11) := by
  obtain ⟨g,v⟩ := sound h
  let e := epoch p (t-3)
  have a := age p e
  refine ⟨e,?_⟩
  rcases stationary g v (show epoch p (t-3)=e from rfl) with ⟨b,r⟩|r
  · exact .inl ⟨b,by omega⟩
  right
  omega

end Rule30.TrackFlag.Walk.Duo

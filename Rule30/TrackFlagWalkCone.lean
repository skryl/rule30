import Rule30.TrackFlagWalkTable

/-! Fold each local inverse in the two Boolean tables against the
true moving-frame recurrence. The unknown boundary is taken from the
same orbit. Both conclusions concern observations of three cells. -/
namespace Rule30.TrackFlag.Walk
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def bit (x : Row) (t : Nat) (r : Int) (u j : Nat) := frame x (t+u) (r+↑j)

theorem foldBit (x : Row) (t : Nat) (r : Int) (u j : Nat) :
    localRule (bit x t r (u+1) j) (bit x t r u (j+1)) (bit x t r u (j+2))=
      bit x t r u j := by
  simp only [bit,←Nat.add_assoc,update,Int.natCast_add,Int.natCast_one,
    show ((2:Nat):Int)=2 by rfl,←Int.add_assoc]
  simp [localRule]

theorem combine (x : Row) (t : Nat) (r : Int) (u j : Nat)
    {a b c : Bool} (v : bit x t r (u+1) j=a)
    (w : bit x t r u (j+1)=b) (z : bit x t r u (j+2)=c) :
    bit x t r u j=localRule a b c := by
  rw [←v,←w,←z,foldBit]

theorem readBack {a b c u v w x y z i j k : Bool}
    (p : a=x) (q : b=y) (r : c=z) (s : u=i) (t : v=j) (l : w=k)
    (h : stopped x y z i j k=true) : stopped a b c u v w=true := by
  rwa [p,q,r,s,t,l]

theorem cone2 (x : Row) (t : Nat) (r : Int)
    (h : ∀j : Nat,j<6 → bit x t r 2 j=true) :
    stopped (bit x t r 0 1) (bit x t r 0 2) (bit x t r 0 3)
      (bit x t r 1 0) (bit x t r 1 1) (bit x t r 1 2)=true := by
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
  apply readBack a1 a2 a3 b0 b1 b2
  exact table2
    (bit x t r 1 6) (bit x t r 1 7)
    (bit x t r 0 8) (bit x t r 0 9)

theorem cone4 (x : Row) (t : Nat) (r : Int)
    (h : ∀j : Nat,j<10 → bit x t r 4 j=true) :
    stopped (bit x t r 0 1) (bit x t r 0 2) (bit x t r 0 3)
      (bit x t r 1 0) (bit x t r 1 1) (bit x t r 1 2)=true := by
  have d9 := combine x t r 3 9 (h 9 (by decide)) rfl rfl
  have d8 := combine x t r 3 8 (h 8 (by decide)) d9 rfl
  have d7 := combine x t r 3 7 (h 7 (by decide)) d8 d9
  have d6 := combine x t r 3 6 (h 6 (by decide)) d7 d8
  have d5 := combine x t r 3 5 (h 5 (by decide)) d6 d7
  have d4 := combine x t r 3 4 (h 4 (by decide)) d5 d6
  have d3 := combine x t r 3 3 (h 3 (by decide)) d4 d5
  have d2 := combine x t r 3 2 (h 2 (by decide)) d3 d4
  have d1 := combine x t r 3 1 (h 1 (by decide)) d2 d3
  have d0 := combine x t r 3 0 (h 0 (by decide)) d1 d2
  have c11 := combine x t r 2 11 rfl rfl rfl
  have c10 := combine x t r 2 10 rfl c11 rfl
  have c9 := combine x t r 2 9 d9 c10 c11
  have c8 := combine x t r 2 8 d8 c9 c10
  have c7 := combine x t r 2 7 d7 c8 c9
  have c6 := combine x t r 2 6 d6 c7 c8
  have c5 := combine x t r 2 5 d5 c6 c7
  have c4 := combine x t r 2 4 d4 c5 c6
  have c3 := combine x t r 2 3 d3 c4 c5
  have c2 := combine x t r 2 2 d2 c3 c4
  have c1 := combine x t r 2 1 d1 c2 c3
  have c0 := combine x t r 2 0 d0 c1 c2
  have b13 := combine x t r 1 13 rfl rfl rfl
  have b12 := combine x t r 1 12 rfl b13 rfl
  have b11 := combine x t r 1 11 c11 b12 b13
  have b10 := combine x t r 1 10 c10 b11 b12
  have b9 := combine x t r 1 9 c9 b10 b11
  have b8 := combine x t r 1 8 c8 b9 b10
  have b7 := combine x t r 1 7 c7 b8 b9
  have b6 := combine x t r 1 6 c6 b7 b8
  have b5 := combine x t r 1 5 c5 b6 b7
  have b4 := combine x t r 1 4 c4 b5 b6
  have b3 := combine x t r 1 3 c3 b4 b5
  have b2 := combine x t r 1 2 c2 b3 b4
  have b1 := combine x t r 1 1 c1 b2 b3
  have b0 := combine x t r 1 0 c0 b1 b2
  have a15 := combine x t r 0 15 rfl rfl rfl
  have a14 := combine x t r 0 14 rfl a15 rfl
  have a13 := combine x t r 0 13 b13 a14 a15
  have a12 := combine x t r 0 12 b12 a13 a14
  have a11 := combine x t r 0 11 b11 a12 a13
  have a10 := combine x t r 0 10 b10 a11 a12
  have a9 := combine x t r 0 9 b9 a10 a11
  have a8 := combine x t r 0 8 b8 a9 a10
  have a7 := combine x t r 0 7 b7 a8 a9
  have a6 := combine x t r 0 6 b6 a7 a8
  have a5 := combine x t r 0 5 b5 a6 a7
  have a4 := combine x t r 0 4 b4 a5 a6
  have a3 := combine x t r 0 3 b3 a4 a5
  have a2 := combine x t r 0 2 b2 a3 a4
  have a1 := combine x t r 0 1 b1 a2 a3
  apply readBack a1 a2 a3 b0 b1 b2
  exact table4
    (bit x t r 3 10) (bit x t r 3 11)
    (bit x t r 2 12) (bit x t r 2 13)
    (bit x t r 1 14) (bit x t r 1 15)
    (bit x t r 0 16) (bit x t r 0 17)

end Rule30.TrackFlag.Walk

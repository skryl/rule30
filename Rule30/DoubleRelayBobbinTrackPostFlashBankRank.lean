import Rule30.DoubleRelayBobbinTrackPostFlashBankSwitch
import Rule30.PentaSpliceTape

/-! Original heads, written children and the generated OR command
are literal cells. At each rank, substituting its child after both
reads gives the entire row for the alternative operand. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
open Penta.Splice
open Rotor.Front.Pair.Compass.Queue.Flare
open Two.Feedback.Five (Held packet)
set_option Elab.async false

def pin (n i : Nat) : Int := east n - 27*↑i
def dateAt (i : Nat) := 65*i+3
def atRank (v : Bits) (i : Nat) := walk (initial v) i

theorem split (v : Bits) {i : Nat} (h : i<v.length) :
    readyIn (atRank v i) true v[i] ((v.take i).contains true) (load (script (v.drop (i+1))) exitRow) := by
  have q := stock (v.take i) (v.drop i)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left (by omega),
    List.drop_eq_getElem_cons h] at q
  exact q

theorem align (v : Bits) (i t : Nat) (j : Int) :
    run (row v) (65*i+t) (pin v.length i+j)=run (atRank v i) t j := by
  rw [row,Beam.translate,atRank,position,show pin v.length i+j-east v.length=j-27*↑i
    by unfold pin;omega]

def Seen (x : Nat → Row) (n i : Nat) (b d : Bool) :=
  let u := 65*i
  let j := pin n i
  x (u+1) (j-1)=(!b) ∧ x (u+2) (j-1)=b ∧
  x (u+3) (j-2)=(!b) ∧ x (u+3) (j-1)=b ∧ x (u+3) j=false ∧ x (u+3) (j+2)=b ∧
  x (u+13) (j-4)=(b || d) ∧ x (u+65) (j-20)=(b || d)

theorem seen (v : Bits) {i : Nat} (h : i<v.length) :
    Seen (run (row v)) v.length i v[i] ((v.take i).contains true) := by
  obtain ⟨e,f,g,k,l,u⟩ := trace (split v h)
  obtain ⟨s,_,t,_⟩ := causal (split v h)
  have z := (align v i 3 0).trans l
  rw [Int.add_zero] at z
  simp only [Seen,Int.sub_eq_add_neg,align]
  exact ⟨e,f,g,k,z,u,s,t⟩

private theorem prefixes (u v w : Bits) :
    Routing.Op.Pins (load (script (u++v)) exitRow) (92*u.length)
      (load (script (u++w)) exitRow) := by
  induction u with
  | nil => intro i a b;simp at a;omega
  | cons b u ih =>
    rw [List.length_cons,show 92*(u.length+1)=92+92*u.length by omega]
    exact Penta.Splice.shield ih true b

theorem upper (u v w : Bits) (j : Int) (l : 0≤j) :
    atRank (u++v) u.length j=atRank (u++w) u.length j := by
  rw [atRank,atRank,walk,walk]
  apply light_cone
  intro k q _
  rw [initial,initial]
  by_cases d : k<0
  · rw [if_pos d,if_pos d]
    exact prefixes u v w k (by omega) d
  rw [if_neg d,if_neg d]

theorem switch (u v : Bits) (b c : Bool) :
    withBit (atRank (u++b::v) u.length) c=atRank (u++c::v) u.length := by
  have g : readyIn (atRank (u++b::v) u.length) true b (u.contains true)
      (load (script v) exitRow) := stock u (b::v)
  have r : readyIn (atRank (u++c::v) u.length) true c (u.contains true)
      (load (script v) exitRow) := stock u (c::v)
  funext j
  by_cases l : j<0
  · exact ((assign g c).base _ l).trans (r.base _ l).symm
  rw [withBit,if_neg (by omega)]
  exact upper u (b::v) (c::v) _ (by omega)

def overwrite (x : Row) (j : Int) (c : Bool) : Row := fun p =>
  if p=j-2 then !c else if p=j-1 ∨ p=j+2 then c else x p

theorem reset (u v : Bits) (b c : Bool) :
    let p := pin (u.length+v.length+1) u.length
    let t := dateAt u.length
    overwrite (run (row (u++b::v)) t) p c=run (row (u++c::v)) t := by
  have g : readyIn (atRank (u++b::v) u.length) true b (u.contains true)
      (load (script v) exitRow) := stock u (b::v)
  have h := regenerate g c
  rw [switch] at h
  funext k
  let j := pin (u.length+v.length+1) u.length
  have eq (d : Bool) :
      run (row (u++d::v)) (dateAt u.length) k=
      run (atRank (u++d::v) u.length) 3 (k-j) := by
    have z := align (u++d::v) u.length 3 (k-j)
    rw [show (u++d::v).length=u.length+v.length+1 by simp;omega,
        show pin (u.length+v.length+1) u.length+(k-j)=k by unfold j;omega] at z
    exact z
  change overwrite _ j _ _=_
  rw [overwrite,eq,eq,←h,write]
  simp only [show k-j= -2 ↔ k=j-2 by omega,
    show k-j= -1 ↔ k=j-1 by omega,show k-j=2 ↔ k=j+2 by omega]

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank

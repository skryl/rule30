import Rule30.CopperWeftProgram

/-! Each controller site is a function of one logical command at most, even after the inverse preparation. -/
namespace Rule30.Copper.Weft
open ForwardLoom.Switch
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
set_option Elab.async false

def cut (n p l : Nat) : Int := atSite (n+3*(count p l-23*p))-78*↑(23*p:Nat)

theorem decompose (n p : Nat) (f : Command) (u : Script) (i : Int) :
    controller n (full p (f::u)) i=
      if u.length=0 ∨ cut n (next p) u.length≤i then
        controller n (single p f u.length) i
      else controller n (full (next p) u) i := by
  cases u with
  | nil => simp [expose,single,padded,count,idle]
  | cons g v =>
    let a := next p
    let L := idle (23*p)++block f
    let R := block g++padded (next a) v
    have z : L.length=a := by rw [show L=idle (23*p)++block f from rfl,
      List.length_append,idleSize,(block_spec f).1];rfl
    have b : count a (g::v).length=a+(22*a+R.length) := by
      rw [←size,padded]
      simp only [List.length_append,idleSize,R,Nat.add_assoc]
    have c : east n R (L.length+22*a)=cut n a (g::v).length := by
      rw [cut,z,b]
      have e : a+(22*a+R.length)-23*a=R.length := by omega
      rw [e,show 23*a=a+22*a by omega]
      rfl
    have hi : single p f (g::v).length=L++idle (22*a+R.length) := by
      unfold single
      rw [b,Nat.add_sub_cancel_left]
    have low : full a (g::v)=idle (L.length+22*a)++R := by
      simp only [full,padded,z,idlePlus,List.append_assoc,R]
    have all : full p (f::g::v)=L++idle (22*a)++R := by
      rw [expose]
      simp only [L,padded,a,List.append_assoc,R]
    rw [all,splitTape n L R _ (by omega),c,fuse,←low,←hi]
    have w : (g::v).length≠0 := by simp
    simp only [or_iff_right w,a]
    split
    · rw [if_neg (by omega)]
    rw [if_pos (by omega)]

/-- A selector using only dimensions and an initial site. -/
def sector (n : Nat) (i : Int) : Nat → Nat → Nat
  | _,0 => 0
  | p,l+1 => if l=0 ∨ cut n (next p) l≤i then 0 else sector n i (next p) l+1

theorem selected (n : Nat) (i : Int) (p : Nat) (u v : Script) (l : u.length=v.length)
    (h : u[sector n i p u.length]?=v[sector n i p u.length]?) :
    controller n (full p u) i=controller n (full p v) i := by
  induction u generalizing v p with
  | nil => cases v <;> simp_all
  | cons f u ih =>
    cases v with
    | nil => simp at l
    | cons g v =>
      have e : v.length=u.length := by simp at l;exact l.symm
      rw [decompose,decompose,e]
      rw [List.length_cons,sector] at h
      split
      · rename_i a
        rw [if_pos a] at h
        simp at h
        rw [h]
      rename_i a
      rw [if_neg a,List.getElem?_cons_succ,List.getElem?_cons_succ] at h
      exact ih _ _ e.symm h

end Rule30.Copper.Weft

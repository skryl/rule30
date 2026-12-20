import Rule30.HiddenFollowPairAlarm

/-!
Two ticks into the stored layout the first operand of each slot
occupies one and only one literal site. Replacing it is equivalent
to changing that input and re-running the entire circuit. This
gives a one-cell query format and a counterfactual test without
needing any edits during the ordinary scan.
-/
namespace Rule30.HiddenFollow.Pair
open HiddenTile
open Relay (play put)
open HiddenSpark (detector measured)
open Ruler (frame)

def probe (k : Nat) := home k+183
def replace (f : Bits) (k : Nat) (d : Bool) : Bits := fun i => if i=k then d else f i
def board (f g w : Bits) := run (load f g w) 2
def scatter (p : Bits) : Bits := fun n => if n%34=16 then p (n/34) else false

variable {x : Row} {f g w : Bits} {k : Nat}

theorem stream (h : Installed x f g w) (a : Initial f g k) (i : Nat) :
    Relay.Transfer x (date k+68*i) (9-10*↑i) (w (address k+i)) := by
  have s := Relay.serve (h.further a (address k+i))
  rw [Nat.zero_add,show (16:Int)-78*↑(address k+i:Nat)+↑(mark k+68*(address k+i):Nat)=
    9-10*↑i by unfold address mark;omega,
    show mark k+68*(address k+i)=date k+68*i by unfold date;omega] at s
  exact s

theorem location (k : Nat) : probe k=199+390*↑k := by unfold probe home;omega

theorem mask (n : Nat) (l : n≠180) (u : n≠181) : dataMask.testBit n=false := by
  by_cases v : n<182
  · have h : ∀i : Fin 182,i.val≠180 → i.val≠181 → dataMask.testBit i.val=false :=
      by decide +kernel
    exact h ⟨n,v⟩ l u
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show dataMask<2^182 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem remote (f g w : Bits) (k : Nat) (d : Bool) (i : Int)
    (l : i≠home k+180) (u : i≠home k+181) :
    load (replace f k d) g w i=load f g w i := by
  rw [load,load]
  by_cases e : i<16
  · rw [if_pos e,if_pos e]
  rw [if_neg e,if_neg e]
  dsimp only
  rw [replace]
  split
  · rename_i h
    rw [separate,separate (f _),mask _ (by unfold home at l;omega) (by unfold home at u;omega)]
    simp
  rfl

theorem local_check : ∀a b,∀i : Fin 6,
    (play (cell a b) 2).testBit (176+i.val)=
      if i.val=5 then a else (play (cell false b) 2).testBit (176+i.val) := by
  decide +kernel

theorem packed (f g w : Bits) (k : Nat) (i : Nat) (l : i<6) :
    board f g w (home k+178+↑i)=if i=5 then f k
      else (play (cell false (g k)) 2).testBit (176+i) := by
  have z := Relay.evolve ((installed f g w).2 k) 2 (176+i) (by omega)
  rw [frame,show home k+↑(176+i:Nat)+↑(2:Nat)=home k+178+↑i by omega,local_check _ _ ⟨i,l⟩] at z
  exact z

theorem raw (f g w : Bits) (k : Nat) : board f g w (probe k)=f k := by
  rw [probe,show home k+183=home k+178+↑(5:Nat) by omega,packed _ _ _ _ _ (by decide),if_pos rfl]

theorem edit (f g w : Bits) (k : Nat) (d : Bool) :
    put (board f g w) (probe k) d=board (replace f k d) g w := by
  funext i
  rw [put]
  by_cases e : i=probe k
  · rw [if_pos e,e,raw,replace,if_pos rfl]
  rw [if_neg e]
  unfold probe at e
  by_cases v : home k+178≤i ∧ i<home k+183
  · let r := (i-(home k+178)).toNat
    have l : r<6 := by unfold r;omega
    rw [show i=home k+178+↑r by unfold r;omega,packed _ _ _ k r l,
      packed _ _ _ k r l,if_neg (by unfold r;omega),if_neg (by unfold r;omega)]
  symm
  apply Rule30.light_cone
  intro j a b
  exact remote _ _ _ _ _ _ (by omega) (by omega)

theorem condition (f g w : Bits) :
    detector.eventually (board f g w) ↔ ∃k,(f k && g k)=true := by
  constructor
  · rintro ⟨t,h⟩
    exact (intersection _ _ w).mp ⟨2+t,by rw [run_add];exact h⟩
  rintro ⟨k,q⟩
  obtain ⟨i,a⟩ := least q
  refine ⟨stamp i-2,?_⟩
  rw [board,←run_add,Nat.add_sub_of_le (by unfold stamp date;omega)]
  exact ((installed f g w).first a).1

theorem read (p : Bits) (a : Initial f g k) :
    let y := board f g (scatter p)
    run y (1263+2652*k) 15=p k ∧ run y (1273+2652*k) 12=p k ∧
    detector.fires (run y (1289+2652*k)) ∧
    ∀t<1289+2652*k, ¬detector.fires (run y t) := by
  obtain ⟨u,v,r,t⟩ := second (scatter p) a
  have e : scatter p (16+34*k)=p k := by
    rw [scatter,if_pos (by omega),show (16+34*k)/34=k by omega]
  rw [←e]
  dsimp only [board]
  simp only [←run_add]
  rw [show 2+(1263+2652*k)=1265+2652*k by omega,
    show 2+(1273+2652*k)=1275+2652*k by omega,
    show 2+(1289+2652*k)=1291+2652*k by omega]
  exact ⟨u,v,r,fun i l => t _ (by omega)⟩

end Rule30.HiddenFollow.Pair

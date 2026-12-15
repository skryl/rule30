import Rule30.TwoSixValveNativeLoad

/-!
A general finite certificate for recovering an eastern suffix
from a prescribed prefix of the stationary input and the first
n accepted taps. The rest of the input and the date are free.
-/
namespace Rule30.Two.Six.Valve.Native
open Ray.Field (Board Calibrated)
open Packet (evolve)
open Ruler (frame)
open Transit.Front (sample)
open Arithmetic (Agree Tape)

def Suffix (x : Row) (j : Int) (v : Nat) := ∀ i : Nat, v.testBit i=x (j+i)

structure Fixture (n : Nat) where
  key : List Bool
  pos : Fin n → Nat
  seed : Nat
  image : Nat
  date : Nat
  length : key.length=n
  packed : Loader.pack key=seed
  rightmost : ∀ i : Fin n, (evolve seed (2^i.val) ^^^ seed) >>> pos i=1
  period : evolve seed (2^n)=seed
  used : date<2^n ∧ evolve seed date=image
  observed : ∀ i : Fin n, image.testBit (pos i)=key[i.val]'(by rw [length];exact i.isLt)

variable {x : Row} {a : Int} {v n : Nat}

theorem Suffix.after (h : Suffix x a v) (t : Nat) : Suffix (frame x t) a (evolve v t) := by
  intro i
  have e : Packet.Has x a (i+1+2*t) v := fun j _ => h j
  rw [e.after (m:=i+1) t (Nat.le_refl _) i (by omega),frame]
  congr 1;omega

theorem Suffix.repeatAt (h : Suffix x a v) (p : evolve v n=v) (t : Nat) :
    Suffix (frame x t) a (evolve v (t%n)) := by
  have r (k : Nat) : Suffix (frame x (n*k)) a v := by
    induction k with
    | zero => simpa [Ruler.origin] using h
    | succ k ih =>
      rw [Nat.mul_succ,Ruler.add]
      have u := ih.after n
      rw [p] at u
      exact u
  have u := (r (t/n)).after (t%n)
  rw [←Ruler.add,Nat.div_add_mod] at u
  exact u

namespace Fixture

variable {s : Board} {t : Nat} {w : List Bool} (r : Fixture n)

theorem seeded (e : r.key<+:w) : Suffix (Loader.seed w).row (Loader.west r.key) r.seed := by
  obtain ⟨u,rfl⟩ := e
  have a : ∀ j≥-2, (Loader.seed (r.key++u)).row j=(Loader.seed r.key).row j := by
    intro j l
    rw [Loader.upper _ _ l,Loader.upper _ _ l]
  have b : ∀ t<r.key.length, run (Loader.seed (r.key++u)).row t (-3)=
      run (Loader.seed r.key).row t (-3) := by
    intro t l
    rw [Loader.emitted _ _ (by simp;omega),Loader.emitted _ _ l,List.getElem_append_left l]
  intro i
  rw [←r.packed,Loader.packed,Loader.determined _ a b _ (by unfold Loader.west;omega)]

theorem taps (h : Calibrated s) (e : Suffix s.row a r.seed) (i : Fin n) :
    s.tap i.val=a+r.pos i := by
  have u (k : Nat) :
      (frame s.row (2^i.val) (a+r.pos i+k) ^^ s.row (a+r.pos i+k))=(1:Nat).testBit k := by
    have y := congrArg (fun z : Nat => z.testBit k) (r.rightmost i)
    simp only [Nat.testBit_shiftRight,Nat.testBit_xor] at y
    rw [show a+(r.pos i:Int)+k=a+↑(r.pos i+k:Nat) by omega,←e,←e.after]
    exact y
  apply Rightmost.unique (h.rays i.val)
  rw [Nat.one_mul]
  constructor
  · have f := u 0
    simp only [Int.natCast_zero,Int.add_zero,show (1:Nat).testBit 0=true by decide] at f
    intro eq
    rw [eq] at f
    simp at f
  intro j l
  let k := (j-(a+(r.pos i:Int))).toNat
  have p : 0<k := by unfold k;omega
  have f := u k
  rw [show a+(r.pos i:Int)+k=j by unfold k;omega,
    Nat.testBit_lt_two_pow (show 1<2^k from Nat.one_lt_two_pow (by omega))] at f
  cases b : frame s.row (2^i.val) j <;> cases c : s.row j <;> simp_all

theorem phase (h : Calibrated s) (z : Suffix s.row a r.seed)
    (v : ∀ j (l : j<n), (s.after t).read j=r.key[j]'(by rw [r.length];exact l)) :
    t%2^n=r.date := by
  let f : Tape := fun j => r.key[j]?.getD false
  have ref : Agree n (sample s.row 1 s.tap 0 0 r.date) f := by
    intro j l
    have e := z.after r.date
    rw [r.used.2] at e
    simp only [sample,Nat.zero_add,Nat.pow_zero,Nat.one_mul,f,
      List.getElem?_eq_getElem (show j<r.key.length by rw [r.length];exact l),
      Option.getD_some,r.taps h z ⟨j,l⟩]
    exact (e _).symm.trans (r.observed ⟨j,l⟩)
  have actual : Agree n (sample s.row 1 s.tap 0 0 (t%2^n)) f := by
    intro j l
    have g := h.rays.periodic 0 0 (t%2^n) n (t/2^n) j l
    rw [Nat.mod_add_div] at g
    rw [←g]
    simp only [sample,Nat.zero_add,Nat.pow_zero,Nat.one_mul,f,
      List.getElem?_eq_getElem (show j<r.key.length by rw [r.length];exact l),Option.getD_some]
    have m := v j l
    rw [Board.read,h.stable] at m
    exact m
  exact (h.rays.unique (Nat.mod_lt _ (Nat.two_pow_pos _)) actual).symm.trans
    (h.rays.unique r.used.1 ref)

theorem loaded {m : Nat} {a : Log.Entry m} {u : Track.Machine m} (p : r.key<+:w)
    (e : Track.Prime (Loader.seed w) w a u) :
    Suffix (frame (Loader.seed w).row u.port.now) (Loader.west r.key) r.image := by
  have z := r.seeded p
  have h := Loader.calibrated w
  obtain ⟨_,_,v,_⟩ := e.loaded h
  have g : ∀ j (l : j<n), ((Loader.seed w).after u.port.now).read j=
      r.key[j]'(by rw [r.length];exact l) := by
    intro j l
    obtain ⟨y,rfl⟩ := p
    rw [v _ (by rw [List.length_append,r.length];omega),List.getElem_append_left
      (by rw [r.length];exact l)]
  have b := z.repeatAt r.period u.port.now
  rw [r.phase h z g,r.used.2] at b
  exact b

end Fixture
end Rule30.Two.Six.Valve.Native

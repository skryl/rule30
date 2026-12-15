import Rule30.OneReach

/-!
Prepend whole laps of silent zero instructions. The padded queue
length is always one modulo the fixed block size. An initially
empty input is represented by one silent zero. The receiver
therefore has one fixed start state independent of the input.
-/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Plan (Target)
open CTS (next)
variable (p : Target)

theorem zeros (n k : Nat) (w : Word) :
    yes p n (List.replicate k false++w) ↔ yes p (n+k) w := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,
      show n+(k+1)=n+1+k by omega,←ih (n+1)]
    let u := List.replicate k false++w
    have r := zero p n u
    refine ⟨?_,r.forward⟩
    rintro ⟨i,h⟩
    have f := progress p n false u []
    rw [List.append_nil] at f
    obtain ⟨t,_,g⟩ := r.later (Nat.succ_lt_succ f) (by nofun) h
    exact ⟨t,g⟩

def pad (w : Word) := (block p-1)*(w.length-1)

def seed (w : Word) := if w=[] then [false] else List.replicate (pad p w) false++w

theorem residue (w : Word) : size 0 (seed p w)=block p*(w.length-1)+1 := by
  have h := block_pos p
  cases w with
  | nil => simp [size,seed]
  | cons x xs =>
    simp [size,seed,pad]
    rw [←Nat.add_assoc,←Nat.succ_mul,show (block p-1).succ=block p by omega]

theorem valid_seed (w : Word) : Valid p (pad p w) w := by
  have h := room p
  have a : w.length-1≤pad p w := Nat.le_mul_of_pos_left _ (by omega)
  unfold Valid size
  rw [Nat.add_mul]
  omega

theorem aligned (w : Word) : source p (pad p w) w=CTS.initial p.prog w := by
  have e : p.prog.size∣pad p w := by
    rw [pad,block,Nat.add_sub_cancel]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  have u : label p (pad p w) = ⟨0,p.prog.positive⟩ := Fin.ext (Nat.mod_eq_zero_of_dvd e)
  rw [source,u];rfl

def boot : State p := ⟨.wait ⟨label p 0,slot p 1⟩,0⟩

theorem first_row (w : Word) : advance (now p 0 (seed p w)) (boot p)=entry p 0 (seed p w) := by
  have l : 0<ForwardTandem.opening 0 (seed p w) := by rw [value,Nat.pow_zero,Nat.one_mul];omega
  have e : slot p (size 0 (seed p w))=slot p 1 := by
    apply Fin.ext
    rw [residue]
    simp [slot]
  rw [boot,scan_wait,now,strobe,if_pos (between p.prog _ l).1,entry,key,e]
  rfl

theorem setup (w : Word) :
    Halts next p.marked (CTS.initial p.prog w) ↔ Accept (now p 0 (seed p w)) (boot p) := by
  rw [←aligned p w,exact_at _ _ _ (valid_seed ..)]
  have z : yes p 0 (seed p w) ↔ yes p (pad p w) w := by
    by_cases e : w=[]
    · subst w
      rw [seed,if_pos rfl]
      have f : yes p 0 [false] ↔ yes p 1 [] := zeros p 0 1 []
      rw [f]
      exact iff_of_false (silent p _) (silent p _)
    rw [seed,if_neg e]
    simpa only [Nat.zero_add] using zeros p 0 (pad p w) w
  rw [←z]
  have r := Route.one (now p 0 (seed p w)) (boot p)
  rw [first_row] at r
  refine ⟨r.forward,?_⟩
  rintro ⟨t,f⟩
  obtain ⟨j,_,e⟩ := r.later (by omega) (by nofun) f
  exact ⟨_,e⟩

end Rule30.One

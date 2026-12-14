import Rule30.ForkLoop

/-!
A fixed pair of periodic tails for each finite program and radius.
Only the four raw input sites vary.
-/
namespace Rule30.Fork
open Reflect MotionDriver
open FiniteDriver (Machine)

def prepare : Machine := (emit RawLaunch.launch).comp
  ((MotionDriver.load RawLaunch.pad).comp reflect)

theorem prepare_ok (y : Motion.Tape) : prepare.run y=RawLaunch.left y := by
  rw [prepare,Machine.combine,emit_ok,Machine.combine,load_ok,reflect_ok]
  rfl

def machine (u : List Cmd) (r : Nat) := startup prepare (device u r)

theorem tail (u : List Cmd) (r : Nat) :
    ∃ a p : Nat, 0<p ∧ a+p≤(machine u r).state.count ∧ ∀ v,
      (∀ i : Int, i≤10-a → seed u r v (i-p)=seed u r v i) ∧
      (∀ i : Int, 23<i → seed u r v i=false) := by
  obtain ⟨a,p,hp,bd,e⟩ := (machine u r).periodic
  rw [machine,startup_ok,prepare_ok] at e
  refine ⟨a,p,hp,bd,fun v => ⟨?_,?_⟩⟩
  · intro i hi
    rw [seed,RawLaunch.row,RawLaunch.row,if_pos (by omega : i-p≤0+10),
      if_pos (by omega : i≤0+10),
      show (0+10-(i-↑p)).toNat=(0+10-i).toNat+p by omega]
    exact e _ (by omega)
  intro i hi
  rw [seed,RawLaunch.row,if_neg (by omega),if_neg (by omega)]

def unpack (w : List Bool) : Fin 16 :=
  ⟨w.foldr (fun b k => b.toNat+2*k) 0%16,by omega⟩

def bits (v : Fin 16) := List.ofFn fun i : Fin 4 => v.val.testBit i.val

theorem unpack_bits : ∀ v : Fin 16, unpack (bits v)=v := by decide +kernel

def encoding (u : List Cmd) (r a p : Nat) (hp : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => seed u r 0 (10-a-i.val)),by
    rw [List.length_ofFn];exact hp⟩
  right := ⟨[false],by decide⟩
  start _ := 11-a
  data w := List.ofFn fun i : Fin (a+13) => seed u r (unpack w) (11-a+i.val)

private theorem wrap {u : List Cmd} {r a p : Nat} (hp : 0<p)
    (e : ∀ i : Int, i≤10-a → seed u r 0 (i-p)=seed u r 0 i) (n : Nat) :
    seed u r 0 (10-a-n)=seed u r 0 (10-a-↑(n%p)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<p
    · rw [Nat.mod_eq_of_lt small]
    let j := n-p
    have h : j+p=n := Nat.sub_add_cancel (by omega)
    have k : n%p=j%p := by
      have f := Nat.add_mod_right j p
      rw [h] at f
      exact f
    rw [show (10:Int)-a-n=10-a-j-p by omega,e _ (by omega),ih j (by omega),k]

theorem encoded (u : List Cmd) (r a p : Nat) (hp : 0<p)
    (e : ∀ v, (∀ i : Int, i≤10-a → seed u r v (i-p)=seed u r v i) ∧
      ∀ i : Int, 23<i → seed u r v i=false) (w : List Bool) :
    (encoding u r a p hp).row w=seed u r (unpack w) := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  split
  · simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    rw [←wrap hp (e 0).1,show (10:Int)-a-↑(11-(a:Int)-i-1).toNat=i by omega]
    exact other _ _ _ _ _ (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  rw [(e _).2 _ (by omega)]
  simp [Period.read]

theorem has_encoding (u : List Cmd) (r : Nat) :
    ∃ a p : Nat, ∃ hp : 0<p, a+p≤(machine u r).state.count ∧
      ∀ v, (encoding u r a p hp).row (bits v)=seed u r v := by
  obtain ⟨a,p,hp,bd,e⟩ := tail u r
  exact ⟨a,p,hp,bd,fun v => by rw [encoded u r a p hp e,unpack_bits]⟩

end Rule30.Fork

import Rule30.WatchPatchRelease

/-!
A diagnostic copy of the deep lane. Changing one currently active
cell reverses the stored phase permanently. The original run needs
no edits. This result establishes that the observed lane can affect
its own future at arbitrarily large distances in time.
-/
namespace Rule30.Watched.Control.Store.Banks

private def middle : List Nat :=
  [21810,87346,152882,218418,283954,349490,480562,546098,
   611634,677170,742706,775474,808242,873778,1004850,1037618]

def altered (x : Nat) := tick false x ^^^ 2^7

private theorem first : ∀ i∈deep, payload true i=false →
    ∀ j : Fin 16, high 3 (altered (i+1048576*j.val))%2^20∈middle := by decide +kernel

private theorem second : ∀ i∈middle, i.testBit 0=false ∧
    ∀ j : Fin 16, let y := act 3 (i+1048576*j.val)
                  y%2^20∈deep ∧ payload true y=true := by decide +kernel

theorem modified {x : Nat} (h : Tagged x true false) :
    let z := high 3 (altered x)
    z.testBit 0=false ∧ Tagged (act 3 z) true true := by
  have u := (match_payload (initial x 20) (by decide) true).symm.trans h.bit
  have i := first _ h.ok u ⟨(x/1048576)%16,by omega⟩
  change high 3 (altered (x%1048576+1048576*((x/1048576)%16)))%2^20∈middle at i
  have y : Match (altered x) (altered (x%2^(20+3+1))) (20+3) := by
    intro k hk
    rw [altered,altered,Nat.testBit_xor,Nat.testBit_xor,
      (initial x (20+3+1)).tick false k hk]
  rw [show x%1048576+1048576*((x/1048576)%16)=x%2^(20+3+1) by omega,←(high_match 3 y).clip] at i
  let z := high 3 (altered x)
  obtain ⟨p,q⟩ := second _ i
  have a := q ⟨(z/1048576)%16,by omega⟩
  change let t := act 3 (z%1048576+1048576*((z/1048576)%16))
         t%2^20∈deep ∧ payload true t=true at a
  rw [show z%1048576+1048576*((z/1048576)%16)=z%2^(20+3+1) by omega] at a
  exact ⟨(initial z 20 0 (by decide)).trans p,Tagged.of_match ⟨a.1,a.2⟩
    (act_match 3 (initial z (20+3+1))) (by decide)⟩

theorem flip_raw (p : Rail) (x : Nat) :
    flip (build p x) 8=build p (x ^^^ 2^7) := by
  funext i
  rw [flip]
  by_cases h : 1≤i
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
    rw [right,right,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases e : 7=j
    · simp [←e]
    rw [if_neg (by omega)]
    simp [e,Ne.symm e]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
  rw [if_neg (by omega),left,left]

theorem perturb {x : Nat} (h : Tagged x true false) (cs : List Nat) :
    let s := launch (3::3::cs) x
    let z := act 3 (high 3 (altered x))
    Tagged z true true ∧ Gap (flip (run s 1) 8) 7 (launch cs z) := by
  obtain ⟨k,t⟩ := modified h
  let p := tape (true::true::true::plan (3::cs))
  have j : run (launch (3::3::cs) x) 1=build p (tick false x) :=
    (Gap.single p false x (fun _ => h.signals.1)).eq
  have u : Gap (build p (altered x)) 3 (launch (3::cs) (high 3 (altered x))) := by
    let r := tape (plan (3::cs))
    let y := altered x
    exact ((Gap.single (shove (shove r true) true) true y (by simp)).trans
      (Gap.single (shove r true) true (tick true y) (by simp))).trans
      (Gap.single r true (tick true (tick true y)) (by simp))
  dsimp only
  rw [j,flip_raw]
  exact ⟨t,u.trans (jump (3::cs) _ k)⟩

end Rule30.Watched.Control.Store.Banks

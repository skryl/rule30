import Rule30.QuickLifetimeSteer

/-!
Exclude premature reports. Two short prefix traces suffice for
the last 140 ticks of the moving pulse. Further away the ordinary
tile agrees on a larger interval than the detector reads.
-/
namespace Rule30.Quick.Seven.Life
open Jump (Form source schedule time cert mask)

private def fragment (last : Bool) : Nat := if last then 0x1ad29571d443 else 0xab8ea21d443

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
private theorem clean : ∀ p : Bool, ∀ d : Fin 70,
    8≤Twenty.depth (fragment p) schedule 46 d.val ∧
    Muted (Decade.word (fragment p) schedule d.val) := by
  decide +kernel

private theorem restart (y t d : Nat) (h : t%7=0) :
    Decade.word y schedule (t+d)=Decade.word (Decade.word y schedule t) schedule d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : schedule (t+d)=schedule d := by
      rw [schedule,schedule,base,base,show (t+d)%7=d%7 by omega]
    rw [show t+(d+1)=t+d+1 by omega,Decade.word,Decade.word,ih,e]

private theorem fits {z : Row} {p : Bool}
    (a : Seen strip0 z (if p then 0 else 15) 0) :
    Jump.Fits z (fragment p) 46 := by
  intro i l
  cases p
  · change Seen strip0 z 15 0 at a
    by_cases q : i<14
    · rw [a.before _ (by omega)]
      exact (show ∀ j : Fin 14, base 0 (1+↑j.val)=(fragment false).testBit j.val
        by decide +kernel) ⟨i,q⟩
    rw [show (1:Int)+↑i=15+↑(i-14) by omega,a.inside _ (by change _<47;omega)]
    have h := (show ∀ j : Fin 32, strip0.bits.testBit j.val=(fragment false).testBit (j.val+14)
      by decide +kernel) ⟨i-14,by omega⟩
    dsimp only at h
    rw [show i-14+14=i by omega] at h
    exact h
  change Seen strip0 z 0 0 at a
  rw [show (1:Int)+↑i=0+↑(1+i:Nat) by omega,a.inside _ (by change _<47;omega)]
  exact (show ∀ j : Fin 46, strip0.bits.testBit (1+j.val)=(fragment true).testBit j.val
    by decide +kernel) ⟨i,l⟩

private theorem near {z : Row} {t d n y : Nat} {p b : Bool}
    (h : Jump.Window z n b) (w : Jump.Fits z y (n+25))
    (a : Seen strip0 (run z t) (if p then 0 else 15) 0)
    (f : t%7=0) (r : t+70≤n) (e : d<70) : Muted (Decade.word y schedule (t+d)) := by
  have x : Agree (Decade.word y schedule t) (fragment p) 46 :=
    fun i l => ((h.frame w t (by omega)) i (by omega)).symm.trans (fits a i l)
  have g : Agree (Decade.word (Decade.word y schedule t) schedule d)
      (Decade.word (fragment p) schedule d) 8 :=
    fun j l => Twenty.track x schedule d _ (Nat.lt_of_lt_of_le l (clean p ⟨d,e⟩).1)
  rw [restart _ _ _ f]
  exact muted g (clean p ⟨d,e⟩).2

private theorem walk {z : Row} {j : Int} (h : Seen strip0 z j 0) (k : Nat) :
    Seen strip0 (run z (70*k)) (j-15*↑k) 0 := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    have y := (complete ih).1.restart (s:=strip0) (by decide +kernel)
    rw [Nat.mul_succ,run_add,show j-15*↑(k+1:Nat)=j-15*↑k-15 by omega]
    exact y

private theorem far {z : Row} {t n y : Nat} {b : Bool}
    (h : Jump.Window z n b) (w : Jump.Fits z y (n+25)) (l : t<n)
    (a : Low (run z t) t) : Muted (Decade.word y schedule t) := by
  have g : Agree (Decade.word y schedule t) (tile (t%7) >>> 1) 8 := by
    intro i q
    rw [←h.frame w t (by omega) _ (by omega),a _ (by omega),base,Nat.testBit_shiftRight,
      show (((1:Int)+↑i)%15).toNat=1+i by omega]
  exact muted g ((show ∀ d : Fin 7, Muted (tile d.val >>> 1) by decide +kernel) ⟨t%7,by omega⟩)

theorem before (n : Nat) (f : Form) (a b : Bool) {y : Nat}
    (w : Jump.Fits (source n f a b) y (time n+25)) (t : Nat) (l : t<time n) :
    Muted (Decade.word y schedule t) := by
  have h := Jump.prepared n f a b
  have z : Loaded (source n f a b) 60 n (mask f a b) := fun _ _ => rfl
  obtain ⟨r,jj,u⟩ := Jump.certified f a b
  let c := cert f a b
  let q := c.1+70*(n+c.2.1+2)
  have g : Flight (source n f a b) q := z.flight r (by unfold offset c;omega)
  by_cases m : t+140<q
  · exact far h w l (g.2.1 t m)
  have e : q=time n := by
    unfold q c time at *
    split at u <;> omega
  have d : time n%7=0 := by unfold time;omega
  by_cases s : t+70<q
  · have p := walk (z.enters r) (n+c.2.1)
    rw [←run_add,show (cert f a b).1+70*(n+c.2.1)=q-140 by unfold q c;omega,
      show 15*↑(n+(cert f a b).2.1+2:Nat)-15-15*↑(n+c.2.1:Nat)=(15:Int) by
        unfold c;omega] at p
    rw [show t=q-140+(t-(q-140)) by unfold time at *;omega]
    exact near (p:=false) h w p (by omega) (by unfold time at *;omega) (by omega)
  rw [show t=q-70+(t-(q-70)) by unfold time at *;omega]
  exact near (p:=true) h w (g.2.2.2 (by unfold time at *;omega)) (by omega)
    (by unfold time at *;omega) (by omega)

end Rule30.Quick.Seven.Life

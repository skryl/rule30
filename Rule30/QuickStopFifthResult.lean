import Rule30.QuickStopBreak
import Rule30.QuickStopFifthBeat
import Rule30.QuickStopFifthGap

/-! The pair of most recent complete blocks tells whether any
pulse has arrived, including in the more recent block. The latch
has no bound on the number of earlier or later trials. -/
namespace Rule30.Quick.Stop.Fifth

def cyclic (x : Row) := ∀ t,run x t 5=run x (t+11) 5
def recovers (x : Row) := ∃ n,∀ t,n≤t → run x t 5=run x (t+11) 5

def changed (x : Row) (k : Nat) :=
  ∃ i,i<11 ∧ run x (11*k+i) 5≠run x (11*k+i+11) 5

variable {p : Stream} {x : Row} {k : Nat}

private theorem signal_edge (h : Installed p x) (m : memory p k=false) (a : p k=true) :
    run x (11*k+11) 5=true := by
  have v := layerAt h k 10 (by decide)
  rw [m,a] at v
  obtain ⟨i,e⟩ := v
  let y := run x (11*k+10)
  let z := (layer false true 10).get i.val
  have u (j : Nat) (l : j<7) : y (1+↑j)=z.testBit j := by
    change y (1+↑j)=Nat.testBit ((layer false true 10).get i.val) j
    have f : j<(layer false true 10).width := Nat.lt_of_lt_of_le l (by decide)
    rw [←e,←Agree.truncate _ _ _ f,low_bit _ (by omega)]
  have b : ∀ j : Fin (layer false true 10).size,
      let q := (layer false true 10).get j.val
      localRule (q.testBit 3) (q.testBit 4) (q.testBit 5)=true := by decide +kernel
  change localRule (y (1+↑(3:Nat))) (y (1+↑(4:Nat))) (y (1+↑(5:Nat)))=true
  rw [u _ (by decide),u _ (by decide),u _ (by decide)]
  exact b i

theorem latch (h : Installed p x) (sp : Spaced p) (k : Nat) :
    changed x k ↔ memory p (k+2)=true := by
  constructor
  · rintro ⟨i,l,n⟩
    apply Classical.byContradiction
    intro a
    have e (j : Nat) (q : j<k+2) : p j=false :=
      Bool.eq_false_iff.mpr (fun u => a ((stored _ _).mpr ⟨j,q,u⟩))
    apply n
    rw [quiet h (fun j y => e j (by omega)),quiet h (fun j y => e j (by omega)),period]
  intro y
  cases m : memory p k with
  | true => exact adjacent h sp m
  | false =>
    cases a : p k with
    | true =>
      refine ⟨0,by decide,?_⟩
      rw [Nat.add_zero,signal_edge h m a]
      have v := read h m 0 (by decide)
      rw [a] at v
      exact v ▸ (by decide : (0x426:Nat).testBit 0≠true)
    | false =>
      have v : memory p (k+1)=false := by rw [memory,m,a];rfl
      have u : p (k+1)=true := by rw [memory,v,Bool.false_or] at y;exact y
      refine ⟨8,by decide,?_⟩
      rw [show 11*k+8+11=11*(k+1)+8 by omega,read h v 8 (by decide),read h m 8 (by decide),a,u]
      decide

theorem exact_stop (h : Installed p x) (sp : Spaced p) :
    (¬recovers x ↔ alarm.eventually x) ∧ (¬cyclic x ↔ alarm.eventually x) ∧
    ((∃ t,mark x t) ↔ alarm.eventually x) := by
  by_cases a : alarm.eventually x
  · obtain ⟨j,f⟩ := earliest (h.event.mp a)
    have b : ¬recovers x := by
      rintro ⟨n,q⟩
      obtain ⟨i,_,y⟩ := irreversible h sp f.1 (t:=n+11*j+8) (by omega)
      exact y (q _ (by omega))
    exact ⟨iff_of_true b a,iff_of_true (fun g => b ⟨0,fun t _ => g t⟩) a,
      iff_of_true ⟨_,(word h f).1⟩ a⟩
  have off (j : Nat) : p j=false := Bool.eq_false_iff.mpr (fun v => a (h.event.mpr ⟨j,v⟩))
  have steady (i : Nat) := quiet h (t:=i) (fun j _ => off j)
  have c : cyclic x := by intro t;rw [steady,steady,period]
  have g : ¬∃ t,mark x t := by
    rintro ⟨t,l,e,f,v⟩
    apply absent (t-2)
    rw [show t-2+1=t-1 by omega,show t-2+2=t by omega,←steady,←steady,←steady]
    exact ⟨e,f,v⟩
  exact ⟨iff_of_false (not_not_intro ⟨0,fun i _ => c i⟩) a,
    iff_of_false (not_not_intro c) a,iff_of_false g a⟩

end Rule30.Quick.Stop.Fifth

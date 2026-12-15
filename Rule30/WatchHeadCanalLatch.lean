import Rule30.WatchHeadCanalKey

/-! One bit between a fixed thirty-cell preparation and five zeros
selects packet transmission or permanent silence. All cells above
the five zeros are free. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
open Packet

def shell : Nat := 0xbce4fc8
def key (v : Bool) := shell+2^30*v.toNat

def Input (x : Row) (b : Int) (v : Bool) :=
  Lower x b 8 ∧ Has x (b+1) 36 (key v)

variable {x : Row} {b : Int} {v : Bool}

theorem assemble (h : Lower x b 8) (q : Has x (b+1) 30 shell)
    (s : x (b+31)=v) (r : ∀ i, b+31<i → i≤b+36 → x i=false) :
    Input x b v := by
  refine ⟨h,?_⟩
  intro i hi
  rw [key,Nat.add_comm,Nat.testBit_two_pow_mul_add _ (by decide : shell<2^30)]
  split
  · exact q _ (by omega)
  by_cases e : i=30
  · rw [show b+1+↑i=b+31 by omega,s,e]
    cases v <;> decide
  have a : v.toNat<2^(i-30) := Nat.lt_of_le_of_lt (by cases v <;> simp <;> omega : v.toNat≤i-30)
    Nat.lt_two_pow_self
  rw [r _ (by omega) (by omega),Nat.testBit_lt_two_pow a]

theorem change (h : Input x b v) (w : Bool) :
    Input (trial x (b+31) w) b w := by
  apply assemble
  · intro i
    rw [trial,if_neg (by omega),h.1]
  · intro i hi
    rw [trial,if_neg (by omega),←h.2 _ (by omega)]
    have p : ∀ a : Bool, ∀ j : Fin 30, (key a).testBit j.val=shell.testBit j.val :=
      by decide +kernel
    exact (p v ⟨i,hi⟩).symm
  · rw [trial,if_pos rfl]
  intro i l u
  rw [trial,if_neg (by omega),show i=b+1+↑(i-b-1).toNat by omega,←h.2 _ (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (by cases v <;> decide : key v<2^31) (Nat.pow_le_pow_right (by decide) (by omega)))

private def block : Nat → Stage → List Stage → Bool
  | t,d,[] => decide (11≤d.width) && d.free.all (fun v => sleeps t (d.val v))
  | t,d,e::es => d.valid e t && block (t+1) e es

private theorem dark {d : Stage} {ds : List Stage} {t : Nat} (h : Lower x b t)
    (p : d.holds x b) (q : block t d ds=true) : Off x b := by
  induction ds generalizing x t d with
  | nil =>
    obtain ⟨y,hy,u⟩ := p
    rw [block,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
    have k := q.2 y hy
    rw [sleeps,decide_eq_true_eq] at k
    apply Locked.forever (t:=t)
    refine ⟨h,d.val y%2^11,k,?_⟩
    intro i hi
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    exact u i (by omega)
  | cons e es ih =>
    rw [block,Bool.and_eq_true] at q
    obtain ⟨a,f,k⟩ := Stage.advance h p q.1
    have w : trace x b t 1 := by
      exact ⟨fun i hi => by rw [show i=0 by omega];exact ⟨h,a⟩,f⟩
    exact w.off (ih f k q.2)

private def high : Stage := ⟨30,0xbce4fc8,[1]⟩
private def highPath : List Stage :=
  [⟨30,0x3873f07d,[3,35]⟩,
   ⟨30,0xc9c1884,[4,36,52]⟩,
   ⟨30,0x17e62dce,[14,22,46,62]⟩,
   ⟨30,0x303b6473,[3,19,35,51]⟩,
   ⟨30,0x18493e9c,[4,28,36,52,60]⟩,
   ⟨30,0x2cffc2e6,[6,14,22,38,46,62]⟩,
   ⟨30,0x2700663a,[2,10,18,34,42,50,58]⟩,
   ⟨30,0x3980bb4a,[6,10,26,30,38,42,54,58,62]⟩,
   ⟨30,0xec1897b,[2,10,18,26,34,42,58]⟩,
   ⟨30,0x1262df08,[7,11,27,31,39,43,55,59,63]⟩,
   ⟨30,0x1fb6419c,[1,9,17,25,33,41,57]⟩,
   ⟨30,0x93e2e7,[3,15,27,31,35,47,51,59,63]⟩,
   ⟨30,0x21fc3638,[1,5,9,17,29,33,37,41,49,53]⟩,
   ⟨30,0x3206534d,[2,4,12,20,26,30,34,36,44,46,50,58,60,62]⟩,
   ⟨30,0x1f0bdd74,[2,6,7,10,15,23,30,34,38,39,42,47,54,55,63]⟩,
   ⟨29,0x1984516,[2,7,15,18,23,34,39,47,50,55]⟩,
   ⟨28,0x2ecedb3,[3,14,19,35,46,51,62]⟩,
   ⟨27,0x627249c,[6,11,38,43,59]⟩,
   ⟨27,0x379ffe6,[8,10,24,40,42,56,58]⟩,
   ⟨27,0x50e003a,[11,12,27,28,43,44,59,60]⟩,
   ⟨27,0x593004a,[7,8,23,24,39,40,55,56]⟩,
   ⟨27,0x4fd80fb,[8,13,16,29,40,45,48,56,61]⟩,
   ⟨27,0x704c108,[4,13,20,25,29,36,45,52,57,61]⟩,
   ⟨27,0x18f639c,[4,14,15,20,23,36,46,47,52,55,63]⟩,
   ⟨26,0x2d134e7,[3,6,28,35,38,44,60]⟩,
   ⟨26,0x25bd738,[4,7,10,36,39,42,52,58]⟩,
   ⟨26,0x3c851cd,[8,10,15,23,26,40,42,47,56,58,63]⟩,
   ⟨26,0x7cda74,[0,10,13,16,26,29,32,42,45,48,58,61]⟩,
   ⟨25,0x874b96,[0,11,22,32,43,48,54]⟩,
   ⟨24,0xc978f3,[1,18,33,39,49,50]⟩,
   ⟨24,0x7f0d1c,[2,26,30,34,50,56,62]⟩,
   ⟨24,0x8195a6,[3,7,11,12,31,35,39,43,55]⟩,
   ⟨24,0xc2f4ba,[0,4,8,16,23,24,32,36,40,52,55,56]⟩,
   ⟨24,0x66178a,[1,13,15,16,23,25,29,33,45,47,48,49,57,61,63]⟩,
   ⟨23,0x3b30db,[2,6,10,30,34,38,42,49,54]⟩,
   ⟨22,0x9d948,[7,15,23,39,47,54,55]⟩,
   ⟨21,0x1e4f7c,[3,19,35,38,51]⟩,
   ⟨21,0x3f107,[4,28,36,52,58,60]⟩,
   ⟨21,0x41b88,[6,11,14,22,38,46,62]⟩,
   ⟨20,0xe28dd,[6,22,38,51,54]⟩,
   ⟨20,0x36d44,[10,18,28,42,50,58]⟩,
   ⟨20,0x5256e,[6,11,27,31,38,43,59,63]⟩,
   ⟨19,0x5fd23,[2,18,23,50,55]⟩,
   ⟨19,0x405f4,[6,16,30,38,48,62]⟩,
   ⟨19,0x60c16,[2,10,25,34,42,57,58]⟩,
   ⟨19,0x31632,[6,10,14,26,38,42,46,54,58]⟩,
   ⟨19,0x5b35e,[11,19,27,35,43,51,59]⟩,
   ⟨19,0x49d43,[8,24,28,40,52,56,60]⟩,
   ⟨19,0x7e564,[7,13,23,29,39,45,61]⟩,
   ⟨19,0x3d3e,[4,8,16,20,36,40,48,52,56]⟩,
   ⟨19,0x45c2,[12,14,22,24,28,44,46,54,56,60,62]⟩,
   ⟨19,0xec66,[3,6,12,19,22,35,38,44,51,54]⟩,
   ⟨18,0x126ba,[11,12,22,38,43,44,54,59]⟩,
   ⟨17,0x1fa8a,[13,18,39,45,50,55]⟩,
   ⟨17,0xadb,[16,20,30,36,52,56,62]⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem highPass : check 8 high highPath=true := by decide +kernel

private def low : Stage := ⟨30,0xbce4fc8,[0]⟩
private def lowPath : List Stage :=
  [⟨30,0x1873f07d,[0,32]⟩,
   ⟨30,0x2c9c1884,[0,32,48]⟩,
   ⟨30,0x27e62dce,[1,25,33,49]⟩,
   ⟨30,0x383b6473,[2,14,26,34,46,50]⟩,
   ⟨30,0xc493e9c,[6,10,18,30,34,38,42,50,54]⟩,
   ⟨30,0x16ffc2e6,[3,11,19,27,31,35,43,55,59,63]⟩,
   ⟨30,0x1200663a,[1,5,9,17,25,29,33,37,41,53,57,61]⟩,
   ⟨30,0x1f00bb4a,[3,5,13,15,21,27,31,35,37,45,47,51,59,61,63]⟩,
   ⟨30,0x181897b,[1,5,9,13,17,21,29,33,37,41,45,49,53,61]⟩,
   ⟨30,0x22c2df08,[3,5,13,21,27,31,35,37,45,47,51,53,59,61,63]⟩,
   ⟨30,0x3666419c,[0,4,8,12,20,28,32,36,40,44,52,60]⟩,
   ⟨30,0x13bbe2e7,[1,7,15,23,29,33,39,45,47,49,55,61,63]⟩,
   ⟨30,0x1c883638,[1,3,5,9,17,27,33,35,37,41,49,51,57]⟩,
   ⟨30,0x7dc534d,[3,5,9,13,15,27,29,31,35,37,41,45,47,51,53,59,61,63]⟩,
   ⟨30,0x2846dd74,[1,5,9,13,17,21,29,31,33,37,41,45,47,49,53,61,63]⟩,
   ⟨30,0x2cea4516,[0,2,4,12,20,26,30,32,34,36,44,46,50,52,58,60,62]⟩,
   ⟨30,0x272bedb3,[1,2,6,7,10,15,23,30,33,34,38,39,42,47,49,54,55,63]⟩,
   ⟨30,0x39e8249c,[0,2,6,8,10,16,18,26,32,34,38,40,42,48,50,54,56,58]⟩,
   ⟨30,0xe2c7fe6,[1,6,10,13,18,25,26,29,30,33,38,42,45,49,54,57,58,61,62]⟩,
   ⟨29,0x1366803a,[6,7,11,22,31,38,39,43,54,55,62]⟩,
   ⟨29,0x1d3ac04a,[0,2,8,10,16,18,24,32,40,42,50,56,58]⟩,
   ⟨29,0x5ca60fb,[1,6,10,13,25,26,29,30,33,38,42,45,49,57,58,61,62]⟩,
   ⟨28,0xc7bb108,[6,7,11,22,31,39,43,54,55]⟩,
   ⟨28,0x6889b9c,[0,8,10,16,18,24,32,40,42,50,56]⟩,
   ⟨28,0xadde8e7,[0,12,24,27,28,31,32,43,44,48,56,59,60,63]⟩,
   ⟨28,0xa442d38,[0,1,7,8,13,23,25,32,33,39,40,45,49,55]⟩,
   ⟨28,0xbee65cd,[1,2,8,14,16,20,26,29,33,34,36,40,45,46,48,49,50,52,56,61]⟩,
   ⟨28,0x823bc74,[2,4,6,10,13,18,23,25,26,29,30,34,36,38,42,45,50,54,55,57,61,63]⟩,
   ⟨28,0xc748696,[0,2,4,6,10,14,15,16,18,20,26,30,34,36,38,42,46,47,48,52,54,58,62,63]⟩,
   ⟨28,0x697caf3,[0,1,2,6,10,15,16,18,23,25,26,30,32,33,34,38,42,47,48,50,54,55,57,58,62,63]⟩,
   ⟨27,0x2f07a1c,[1,2,6,7,15,23,30,33,34,38,39,47,49,55,63]⟩,
   ⟨26,0x2188b26,[2,6,7,15,18,23,34,38,47,50,54,55]⟩,
   ⟨26,0x32dd9fa,[6,8,10,16,18,30,32,38,40,42,48,54,58,62]⟩,
   ⟨26,0x1e44e0a,[2,10,18,25,26,29,30,34,42,45,49,57,58,61,62]⟩,
   ⟨25,0x3ef31b,[7,10,15,23,30,47,54,55,63]⟩,
   ⟨24,0x421da8,[3,6,19,35,38,54]⟩,
   ⟨23,0x6724ac,[10,23,39,42,55,58]⟩,
   ⟨23,0x39ffa7,[10,16,26,42,48,56,58]⟩,
   ⟨23,0x4e00b8,[11,12,24,27,43,56,59]⟩,
   ⟨23,0x73018d,[8,13,23,24,40,45,55,56]⟩,
   ⟨23,0x1d82d4,[13,16,20,29,36,45,48,52,61]⟩,
   ⟨22,0x24c656,[11,43,44,48,60]⟩,
   ⟨22,0x3f6bd3,[7,24,25,39,40,56]⟩,
   ⟨22,0x1285c,[8,13,14,40,45,46,56]⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem lowPass : block 8 low lowPath=true := by decide +kernel

theorem report (h : Input x b true) (n : Nat) :
    First x (b-41*↑n) (55+129*n) ∧ Pulse (run x (55+129*n)) (b-41*↑n) := by
  have a := verified h.1 (show high.holds x b from ⟨1,by decide,h.2⟩) highPass
  exact deliver a.1 ⟨a.1.2.phase (by decide),a.2⟩ n

theorem quiet (h : Input x b false) : Off x b :=
  dark h.1 (show low.holds x b from ⟨0,by decide,h.2⟩) lowPass

theorem verdict {n : Nat} (h : Input x (site n) v) :
    Watched.alarm.eventually x ↔ v=true := by
  cases v
  · exact iff_of_false (absent (quiet h)) (by decide)
  exact ⟨fun _ => rfl,fun _ => ⟨_,(fires (report h n).1).1⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch

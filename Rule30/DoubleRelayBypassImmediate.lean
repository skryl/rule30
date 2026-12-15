import Rule30.DoubleRelayBypassInput

/-!
A one-row reader for the immediately active seed. At time zero it
uses the literal single input site. For the rest of the opening pass
it reads the packet at the first full launch, then uses only the
ordinary clock and rails.
-/
namespace Rule30.Two.RelayBypass.Seed
open RelayBits (Stage up gap slots span parity)
open RelayRuler (extent padding mask)
open Choice (center distance)
open Choice.Index (tag)
open Feedback.Wall

def current (z : Row) (b : Nat) :=
  let (m,t) := Choice.Index.read z b
  let w := Ferry.total m/3
  if t<age w+1036 then
    let e := if t=age w then z (6*m-480*w+72)
      else run z (age w+1036-t) (6*m-480*(w+1)+74)
    checkpoint w (Stage.entry w) e (t+4-age w)
  else RelayBypass.current z b

variable {w t b k : Nat} {e : Bool}

theorem next (p : 0<w) (e : Bool) :
    run (row w e) 1036 (center (2*w-1) (padding 0 w)+74)=e := by
  have q := live 0 w false e (n:=2*w-1) (by rw [(indexed _).1];omega)
  rw [(indexed _).1,sign,show wait w (2*w-1)=1036 by unfold wait;omega] at q
  obtain ⟨r,a,h⟩ := q
  rw [row,h]
  have s := (Choice.positioned r (2*w-1) (padding 0 w) 0 74).trans a.launch.2.2.1
  rw [run,show (2*w-1+1)/2=w by omega,RelayRuler.switch _ e,Bool.xor_self,Bool.false_xor] at s
  exact s

theorem index (w : Nat) (e : Bool) (h : t≤1040*(2*w)+4)
    (hb : tag (extent 0 w)+↑(1040*slots 0 w+8:Nat)≤b) :
    Choice.Index.read (run (row w e) t) b=(extent 0 w,age w+t) := by
  have a := (matched 0 w false e).advance t
  rw [(indexed _).1,(indexed _).2,show 3*w-2*w=w by omega] at a
  rw [(indexed _).2] at hb
  exact a.recover (by change age w+t≤1040*slots 0 w+8;rw [(indexed _).2];unfold age;omega)
    (by change tag (extent 0 w)+↑(age w+t:Nat)≤b;unfold age;omega)

theorem sampled (w : Nat) (p : 0<w) (e : Bool) (h : t≤1040*(2*w)+4)
    (hb : tag (extent 0 w)+↑(1040*slots 0 w+8:Nat)≤b) :
    current (run (row w e) t) b=
      if t<1036 then checkpoint w (Stage.entry w) e (t+4)
      else RelayBypass.current (run (row w e) t) b := by
  rw [current,index w e h hb]
  dsimp only
  have u : Ferry.total (extent 0 w)/3=w := by
    change Ferry.total (RelayTrack.extent mask (up 0 w) (up w 0))/3=w
    rw [RelayTrack.total_eq];unfold up;omega
  rw [u]
  split
  · rw [if_pos (show t<1036 by omega),show age w+t+4-age w=t+4 by omega]
    have r : extent 0 w=distance (3*w) (padding 0 w) := by rw [← (indexed w).2];rfl
    split
    · rw [show t=0 by omega,run,show (6:Int)*↑(extent 0 w)-480*w+72=site w by
        rw [r];unfold site center distance;omega]
      exact congrArg (fun g => checkpoint w (Stage.entry w) g (0+4)) (input_bit w e p)
    rw [← run_add,show t+(age w+1036-(age w+t))=1036 by omega,
      show (6:Int)*↑(extent 0 w)-480*(↑w+1)+74=center (2*w-1) (padding 0 w)+74 by
        rw [r];unfold center distance;omega,next p e]
  rw [if_neg (show ¬t<1036 by omega)]

theorem exact (w : Nat) (p : 0<w) (e : Bool) (h : t≤1040*(2*w)+4)
    (hb : tag (extent 0 w)+↑(1040*slots 0 w+8:Nat)≤b) :
    let n := 2*w-(t+4)/1040
    let a := Stage.locate w n
    current (run (row w e) t) b=checkpoint w a (parity w ^^ e ^^ parity a.magnitude) ((t+4)%1040) := by
  rw [sampled w p e h hb]
  dsimp only
  split
  · rw [show (t+4)/1040=0 by omega,Nat.sub_zero,RelayRuler.begins (.first p),
        Stage.entry_group _ p,RelayRuler.switch _ e,Bool.xor_self,Bool.false_xor,
        Nat.mod_eq_of_lt (show t+4<1040 by omega)]
  let n := 2*w-(t+4)/1040
  have r := RelayBypass.read 0 w false e (n:=n) (t:=(t+4)%1040)
    (by rw [(indexed _).1];unfold n;omega) (by omega) (by unfold n;omega) hb
  dsimp only at r
  rw [(indexed _).1,sign,show wait w n+(t+4)%1040=t by unfold wait n;omega] at r
  exact r

theorem first (w : Nat) (p : 0<w) (e : Bool)
    (hb : tag (extent 0 w)+↑(1040*slots 0 w+8:Nat)≤b) :
    current (encoding.row (input w e)) b=some (branch w e) := by
  rw [launch _ _ p]
  have a := sampled w p e (t:=0) (by omega) hb
  rw [run,if_pos (by decide),entry_test _ _ p,initial,if_neg (by simp)] at a
  exact a

theorem count (p : 0<k) (a : Nat) (e : Bool)
    (hb : tag (extent 0 (groups k a))+↑(1040*slots 0 (groups k a)+8:Nat)≤b) :
    let ts := schedule k a e
    let z := encoding.row (input (groups k a) e)
    ts.Pairwise (· < ·) ∧ ts.length=(if e then 1 else a+1) ∧
    (∀ t∈ts, 1036≤t ∧ t≤delay (groups k a) k) ∧
    (∀ t, 0<t → t≤delay (groups k a) k →
      ((∃ q, current (run z t) b=some q ∧ q.pc=.branch) ↔ t∈ts)) := by
  obtain ⟨o,l,m,u⟩ := RelayBypass.count p a false e hb
  refine ⟨o,l,m,?_⟩
  intro t r s
  have h := bigger k a
  have v : 0<groups k a := by omega
  have bound : t≤1040*(2*groups k a)+4 := by unfold delay at s;omega
  rw [launch _ _ v,sampled _ v e bound hb]
  by_cases j : t<1036
  · rw [if_pos j]
    apply iff_of_false
    · rintro ⟨q,f,g⟩
      have := checkpoint_branch f g
      omega
    exact fun z => Nat.not_le.mpr j (m _ z).1
  rw [if_neg j]
  exact u _ r s

theorem pulse (w : Nat) (p : 0<w) (e : Bool) (t : Nat) :
    detector.fires (run (encoding.row (input w e)) t) ↔
      4+t=Choice.time (2*w) (padding 0 w) ∧ e=parity w := by
  rw [launch _ _ p,row]
  have s := RelayRuler.start 0 w false (by simp [gap,p])
  rw [(indexed _).1,sign] at s
  rw [switched,RelayRuler.fork,(indexed _).1,(s.after p e).2]
  exact and_congr Iff.rfl (by cases parity w <;> cases e <;> decide)

end Rule30.Two.RelayBypass.Seed

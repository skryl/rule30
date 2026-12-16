import Rule30.PentaSlantFault

/-! On a tie with at least 42 high packets, the extra pulse crosses
every subsequent slot and reaches the fixed detector. -/
namespace Rule30.Penta.Slant
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Pace HiddenTile.Balance
set_option Elab.async false

theorem untouched (k : Nat) (u v : Word) :
    Cold (scar k u v) (site k u v (release u)) 9 (part v (17*k)) := by
  let j := laneAt k u v
  let t := release u
  have h := (coldAt k u true v t (by unfold t release;omega)).endOf
  have m := measure true
  rw [m.1,show laneAt k u v+8226-↑(8226:Nat)=j by unfold j;omega] at h
  have p : t%17=9 := (laterPhase false 0 u).2
  have a := h.phase_eq (q:=9) (by omega)
  rw [rest,←List.append_assoc] at a
  have r := strip a
  have e : Pace.width (part v (17*k))=8280*v.length+1326*k := by
    rw [(shape _ _).1];omega
  change Strip _ (j-↑(Pace.width (part v (17*k)))) (Pace.width (part v (17*k)))
    (image 9 (part v (17*k))) at r
  apply cold
  intro i l
  rw [scar,change,if_neg (by omega)]
  have f := r i l
  rw [←upper k _ _ _ (by
    unfold j laneAt position launch
    rw [e,List.length_append,List.length_cons,show u.length+1+v.length=u.length+(v.length+1) by omega]
    omega),Ruler.frame] at f
  rw [slot,encoded,site,
    show laneAt k u v+↑(release u)-↑(Pace.width (part v (17*k)))+↑i=
      j-↑(Pace.width (part v (17*k)))+↑i+↑t by unfold t j;omega]
  exact f

def runout (k : Nat) (v : Word) := 161+7140*v.length+170*v.count true+1156*(k-41)

theorem pulse (k : Nat) (u v : Word) (l : 42≤k)
    (h : (u++true::v).count true=k) :
    Balance.detector.fires (run (scar k u v) (runout k v)) := by
  let m := 17*(k-41)
  have z := reenter (scarred k u v) (untouched k u v)
  have f : part v (17*k)=part v m++blanks (17*k-m) := by
    unfold part blanks m
    rw [List.append_assoc,
      HiddenTile.Balance.concat,show 17*(k-41)+(17*k-17*(k-41))=17*k by omega]
  rw [f] at z
  have a := z.travel.word
  have e := shape v m
  rw [←Ruler.add,e.1,e.2.1,
    show 161+(7140*v.length+170*v.count true+68*m)=runout k v by unfold runout m;omega] at a
  rw [List.count_append,List.count_cons_self] at h
  rw [HiddenTile.Balance.fires]
  rw [show (-12:Int)-↑(runout k v)=site k u v (release u)-↑(8280*v.length+78*m) by
    unfold site laneAt position launch port time release crossing runout m
    omega]
  exact a

end Rule30.Penta.Slant
